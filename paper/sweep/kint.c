/*
 * kint.c -- Grundy values of the remove-k-pins game .0^(k-1)7 for ONE k,
 * on integers, by lazy per-run cursors in a two-level calendar.
 *
 * Game: a move removes exactly k adjacent pins from a row of n, leaving rows
 * of i and n-k-i pins (either may be empty).  So for n >= k
 *     G(n) = mex { G(i) xor G(m-i) : 0 <= i <= m },  m = n - k,
 * and G(n) = 0 for n < k.
 *
 * G is kept run-length encoded: run r is [s_r, e_r] with value v_r.  The
 * option set at m is the union over unordered run pairs A <= B with
 * s_A + s_B <= m <= e_A + e_B of {v_A xor v_B}.  For each run A we keep two
 * cursors: the next run B to ENTER (at m = s_A + s_B) and the next run to
 * LEAVE (at m = e_A + e_B + 1).  Each cursor has exactly one pending event,
 * held in an intrusive linked list of a calendar (fine ring of 2^16
 * positions, coarse buckets of 2^16 above it), or parked while it waits for
 * the next run to start or the open run to close.  count[w] is the number of
 * active pairs with xor w; the mex is the first w with count 0.
 *
 * Written from the game's definition.
 *
 * Usage: kint -k K -M MBLK [-o RUNSFILE] [-q]
 *   computes G(n) for every n < MBLK*K, prints every losing n >= k,
 *   progress every 100 blocks, and writes the runs "start value" to RUNSFILE.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

#ifndef FBITS
#define FBITS 16
#endif
#define FSIZE (1u << FBITS)
#define WMAX 16384
#define NIL 0xffffffffu

typedef struct { uint32_t s, e, v; } run_t;

static run_t *runs;
static uint32_t nruns, cap;
static uint32_t *hi, *lo;          /* cursors per run */
static uint32_t *nxt, *evpos;      /* per node: list link, event position */
static uint32_t fhead[FSIZE];
static uint32_t *chead;
static uint32_t penter = NIL, pleave = NIL;
static uint32_t count[WMAX];
static uint64_t nzbits[WMAX / 64];
static uint64_t mmax;              /* last m processed */
static uint64_t wbase;             /* current fine window start */
static uint64_t nevents;

static void grow(void)
{
    uint32_t nc = cap ? cap * 2 : 1u << 16;
    runs = realloc(runs, (size_t)nc * sizeof *runs);
    hi = realloc(hi, (size_t)nc * sizeof *hi);
    lo = realloc(lo, (size_t)nc * sizeof *lo);
    nxt = realloc(nxt, (size_t)2 * nc * sizeof *nxt);
    evpos = realloc(evpos, (size_t)2 * nc * sizeof *evpos);
    if (!runs || !hi || !lo || !nxt || !evpos) {
        fprintf(stderr, "out of memory\n");
        exit(2);
    }
    cap = nc;
}

static inline void schedule(uint32_t node, uint64_t pos)
{
    if (pos > mmax)
        return;                    /* beyond the range: never needed */
    evpos[node] = (uint32_t)pos;
    if (pos < wbase + FSIZE) {
        uint32_t b = (uint32_t)(pos & (FSIZE - 1));
        nxt[node] = fhead[b];
        fhead[b] = node;
    } else {
        uint32_t b = (uint32_t)(pos >> FBITS);
        nxt[node] = chead[b];
        chead[b] = node;
    }
}

static inline void bump(uint32_t w, int d)
{
    if (w >= WMAX) {
        fprintf(stderr, "value %u exceeds WMAX\n", w);
        exit(2);
    }
    if (d > 0) {
        if (count[w]++ == 0)
            nzbits[w >> 6] |= 1ull << (w & 63);
    } else {
        if (--count[w] == 0)
            nzbits[w >> 6] &= ~(1ull << (w & 63));
    }
}

static inline uint32_t mex(void)
{
    for (uint32_t i = 0; i < WMAX / 64; i++)
        if (~nzbits[i])
            return i * 64 + (uint32_t)__builtin_ctzll(~nzbits[i]);
    fprintf(stderr, "mex overflow\n");
    exit(2);
}

static void newrun(uint64_t start, uint32_t val)
{
    if (nruns == cap)
        grow();
    uint32_t r = nruns++;
    runs[r].s = (uint32_t)start;
    runs[r].e = NIL;
    runs[r].v = val;
    /* parked enter cursors were waiting for this run */
    uint32_t node = penter;
    penter = NIL;
    while (node != NIL) {
        uint32_t nn = nxt[node], a = node >> 1;
        schedule(node, (uint64_t)runs[a].s + start);
        node = nn;
    }
    hi[r] = r;
    lo[r] = r;
    schedule(2 * r, 2 * start);    /* pair (r, r) enters at 2 s_r */
    nxt[2 * r + 1] = pleave;       /* (r, r) leaves after r closes */
    pleave = 2 * r + 1;
}

static void closerun(uint64_t end)
{
    uint32_t r = nruns - 1;
    runs[r].e = (uint32_t)end;
    uint32_t node = pleave;
    pleave = NIL;
    while (node != NIL) {
        uint32_t nn = nxt[node], a = node >> 1;
        schedule(node, (uint64_t)runs[a].e + end + 1);
        node = nn;
    }
}

static void event(uint32_t node)
{
    uint32_t a = node >> 1;
    nevents++;
    if (!(node & 1)) {             /* enter */
        uint32_t b = hi[a]++;
        bump(runs[a].v ^ runs[b].v, +1);
        if (hi[a] < nruns)
            schedule(node, (uint64_t)runs[a].s + runs[hi[a]].s);
        else {
            nxt[node] = penter;
            penter = node;
        }
    } else {                       /* leave */
        uint32_t b = lo[a]++;
        bump(runs[a].v ^ runs[b].v, -1);
        uint32_t c = lo[a];
        if (runs[c].e != NIL)
            schedule(node, (uint64_t)runs[a].e + runs[c].e + 1);
        else {
            nxt[node] = pleave;
            pleave = node;
        }
    }
}

int main(int argc, char **argv)
{
    uint64_t k = 0, mb = 0;
    const char *outfile = NULL;
    int quiet = 0, opt;
    while ((opt = getopt(argc, argv, "k:M:o:qh")) != -1) {
        switch (opt) {
        case 'k': k = strtoull(optarg, NULL, 10); break;
        case 'M': mb = strtoull(optarg, NULL, 10); break;
        case 'o': outfile = optarg; break;
        case 'q': quiet = 1; break;
        default:
            fprintf(stderr, "usage: kint -k K -M MBLK [-o RUNSFILE] [-q]\n"
                    "  -k/K pins removed per move, -M/MBLK compute n < MBLK*K,\n"
                    "  -o runs file, -q no progress lines\n");
            return opt == 'h' ? 0 : 1;
        }
    }
    if (k < 1 || mb < 2) {
        fprintf(stderr, "need -k >= 1 and -M >= 2\n");
        return 1;
    }
    uint64_t nmax = mb * k;        /* compute G(n) for n < nmax */
    if (nmax >= 0xfffffff0ull) {
        fprintf(stderr, "range too large for 32-bit positions\n");
        return 1;
    }
    mmax = nmax - 1 - k;
    chead = malloc(((nmax >> FBITS) + 2) * sizeof *chead);
    memset(chead, 0xff, ((nmax >> FBITS) + 2) * sizeof *chead);
    memset(fhead, 0xff, sizeof fhead);
    wbase = 0;
    time_t t0 = time(NULL);

    newrun(0, 0);                  /* G = 0 on [0, k) */
    uint64_t nzero = 0;
    for (uint64_t m = 0; m <= mmax; m++) {
        if (m && (m & (FSIZE - 1)) == 0) {
            wbase = m;             /* new window: spread its coarse bucket */
            uint32_t node = chead[m >> FBITS];
            chead[m >> FBITS] = NIL;
            while (node != NIL) {
                uint32_t nn = nxt[node];
                uint32_t b = evpos[node] & (FSIZE - 1);
                nxt[node] = fhead[b];
                fhead[b] = node;
                node = nn;
            }
        }
        uint32_t fb = (uint32_t)(m & (FSIZE - 1));
        uint32_t node = fhead[fb];
        fhead[fb] = NIL;
        while (node != NIL) {
            uint32_t nn = nxt[node];
            event(node);
            node = nn;
        }
        uint32_t g = mex();
        uint64_t n = m + k;
        if (g != runs[nruns - 1].v) {
            closerun(n - 1);
            newrun(n, g);
            if (g == 0) {
                printf("LOSE %llu\n", (unsigned long long)n);
                fflush(stdout);
            }
        }
        if (g == 0)
            nzero++;
        if (!quiet && (n + 1) % k == 0 && ((n + 1) / k) % 100 == 0) {
            fprintf(stderr, "block %llu of %llu: %u runs, %llu events, "
                    "%lds\n", (unsigned long long)((n + 1) / k),
                    (unsigned long long)mb, nruns,
                    (unsigned long long)nevents, (long)(time(NULL) - t0));
        }
    }
    printf("DONE k %llu n < %llu runs %u losing_n_ge_k %llu events %llu "
           "seconds %ld\n", (unsigned long long)k, (unsigned long long)nmax,
           nruns, (unsigned long long)nzero, (unsigned long long)nevents,
           (long)(time(NULL) - t0));
    if (outfile) {
        FILE *f = fopen(outfile, "w");
        if (!f) {
            perror(outfile);
            return 2;
        }
        for (uint32_t r = 0; r < nruns; r++)
            fprintf(f, "%u %u\n", runs[r].s, runs[r].v);
        fclose(f);
    }
    return 0;
}
