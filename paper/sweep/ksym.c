/*
 * ksym.c -- the remove-k-pins game .0^(k-1)7 for ALL large k at once.
 *
 * Positions are linear forms (a, b) = a*k + b, ordered lexicographically
 * (a first), which is the true order once k is large.  G is kept as
 * intervals: interval i starts at form st_i = (a_i, b_i) and has value V_i;
 * interval 0 is [(0,0), (1,0)) with value 0 (no move from n < k).
 *
 * For n = m + k the options are G(i) xor G(m-i).  An unordered pair of
 * intervals p <= q is active for m in [st_p + st_q, st_{p+1} + st_{q+1} - 2]:
 * it STARTS at st_p + st_q and LEAVES at st_{p+1} + st_{q+1} - (0,1).  Both
 * event forms of a pair are processed in lexicographic order, block by block
 * (block = a).  In m-block c every start event comes from intervals in blocks
 * a1 + a2 = c and every leave event from intervals p+1, q+1 in blocks
 * a1 + a2 = c, so all events of block c are enumerated from the intervals
 * already known, counting-sorted by b, and swept with a running count[w] of
 * active pairs per xor value w.  The mex after the events at (c, b) is G at
 * n = (c+1, b); a change of value starts a new interval there.
 *
 * Validity: the computation is the true G_k wherever the lexicographic order
 * of all event forms is the true order at k.  Within a block the order is by
 * b and holds for every k; across consecutive nonempty event blocks c < c'
 * it holds iff k*(c'-c) > bmax(c) - bmin(c').  The program records the least
 * k for which every such comparison so far holds (T_order).  It also counts
 * pairs of equal-valued distinct intervals (count[0]) to report near misses.
 *
 * Written from the game's definition; shares no code with
 * kint.c.
 *
 * Usage: ksym -C CMAX [-o INTERVALS] [-l NEARMISSLOG] [-q]
 *   sweeps m-blocks 0..CMAX.
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

#define WMAX 16384

static int32_t *ia, *ib;
static uint32_t *iv;
static uint32_t nint, icap;
static uint32_t *bfirst;            /* bfirst[a] = first interval of block a */
static int32_t *bminb;              /* min b among interval starts of block a */
static uint32_t count[WMAX];
static uint64_t nz[WMAX / 64];

static void addint(int32_t a, int32_t b, uint32_t v)
{
    if (nint == icap) {
        icap = icap ? icap * 2 : 1u << 16;
        ia = realloc(ia, (size_t)icap * 4);
        ib = realloc(ib, (size_t)icap * 4);
        iv = realloc(iv, (size_t)icap * 4);
        if (!ia || !ib || !iv) {
            fprintf(stderr, "out of memory\n");
            exit(2);
        }
    }
    ia[nint] = a;
    ib[nint] = b;
    iv[nint] = v;
    nint++;
}

static inline void apply(uint32_t ws)
{
    uint32_t w = ws >> 1;
    if (ws & 1) {
        if (count[w]++ == 0)
            nz[w >> 6] |= 1ull << (w & 63);
    } else {
        if (--count[w] == 0)
            nz[w >> 6] &= ~(1ull << (w & 63));
    }
}

static inline uint32_t mex(void)
{
    for (uint32_t i = 0; i < WMAX / 64; i++)
        if (~nz[i])
            return i * 64 + (uint32_t)__builtin_ctzll(~nz[i]);
    fprintf(stderr, "mex overflow\n");
    exit(2);
}

/*
 * Enumerate the events of block c.  pass 0 fills hist[b - lo]; pass 1
 * scatters packed (w << 1 | start) into out via pos[].
 */
static uint64_t enumerate(int32_t c, int32_t lo, uint32_t *hist,
                          uint64_t *pos, uint32_t *out, int pass)
{
    uint64_t n = 0;
    for (int32_t a1 = 0; 2 * a1 <= c; a1++) {
        int32_t a2 = c - a1;
        uint32_t p0 = bfirst[a1], p1 = bfirst[a1 + 1];
        uint32_t q0 = bfirst[a2], q1 = bfirst[a2 + 1];
        if (p0 == p1 || q0 == q1)
            continue;
        /* starts: p in block a1, q in block a2, p <= q */
        for (uint32_t p = p0; p < p1; p++) {
            int32_t bp = ib[p];
            uint32_t vp = iv[p];
            uint32_t qs = a1 == a2 ? p : q0;
            for (uint32_t q = qs; q < q1; q++) {
                int32_t off = bp + ib[q] - lo;
                if (pass == 0)
                    hist[off]++;
                else
                    out[pos[off]++] = ((vp ^ iv[q]) << 1) | 1u;
            }
            n += q1 - qs;
        }
        /* leaves: p' = p+1 in block a1, q' = q+1 in block a2, p' <= q' */
        if (a1 == 0)
            continue;
        for (uint32_t pp = p0; pp < p1; pp++) {
            int32_t bp = ib[pp] - 1;
            uint32_t vp = iv[pp - 1];
            uint32_t qs = a1 == a2 ? pp : q0;
            for (uint32_t qq = qs; qq < q1; qq++) {
                int32_t off = bp + ib[qq] - lo;
                if (pass == 0)
                    hist[off]++;
                else
                    out[pos[off]++] = (vp ^ iv[qq - 1]) << 1;
            }
            n += q1 - qs;
        }
    }
    return n;
}

int main(int argc, char **argv)
{
    int32_t cmax = 0;
    const char *outfile = NULL, *nmfile = NULL;
    const char *savefile = NULL, *resumefile = NULL;
    int quiet = 0, opt, savesec = 600;
    while ((opt = getopt(argc, argv, "C:o:l:s:r:e:qh")) != -1) {
        switch (opt) {
        case 'C': cmax = atoi(optarg); break;
        case 'o': outfile = optarg; break;
        case 'l': nmfile = optarg; break;
        case 's': savefile = optarg; break;
        case 'r': resumefile = optarg; break;
        case 'e': savesec = atoi(optarg); break;
        case 'q': quiet = 1; break;
        default:
            fprintf(stderr, "usage: ksym -C CMAX [-o INTERVALS] "
                    "[-l NEARMISSLOG] [-s SAVE] [-r RESUME] [-e SECONDS] [-q]\n"
                    "  -C/CMAX last m-block swept, -o intervals file "
                    "(a b value), -l near-miss log,\n"
                    "  -s checkpoint file written every -e seconds "
                    "(default 600) and at the end,\n"
                    "  -r resume from a checkpoint, -q no progress\n");
            return opt == 'h' ? 0 : 1;
        }
    }
    if (cmax < 1) {
        fprintf(stderr, "need -C >= 1\n");
        return 1;
    }
    bfirst = calloc((size_t)cmax + 4, sizeof *bfirst);
    bminb = calloc((size_t)cmax + 4, sizeof *bminb);
    FILE *nm = nmfile ? fopen(nmfile, resumefile ? "a" : "w") : NULL;

    uint32_t *hist = NULL;
    uint64_t *pos = NULL, hcap = 0;
    uint32_t *ev = NULL;
    uint64_t evcap = 0, total = 0;
    int32_t prevc = -1, prevbmax = 0;
    int64_t torder = 1;
    time_t t0 = time(NULL);
    uint32_t nzero = 1;
    int32_t c0 = 0;
    if (resumefile) {
        FILE *f = fopen(resumefile, "rb");
        if (!f) {
            perror(resumefile);
            return 2;
        }
        uint32_t n;
        int ok = fread(&c0, 4, 1, f) == 1 && fread(&n, 4, 1, f) == 1 &&
                 fread(&nzero, 4, 1, f) == 1 && fread(&prevc, 4, 1, f) == 1 &&
                 fread(&prevbmax, 4, 1, f) == 1 &&
                 fread(&torder, 8, 1, f) == 1 && fread(&total, 8, 1, f) == 1;
        if (!ok || c0 > cmax + 1) {
            fprintf(stderr, "bad checkpoint\n");
            return 2;
        }
        while (icap < n)
            addint(0, 0, 0);
        nint = n;
        ok = fread(ia, 4, n, f) == n && fread(ib, 4, n, f) == n &&
             fread(iv, 4, n, f) == n &&
             fread(bfirst, 4, (size_t)c0 + 1, f) == (size_t)c0 + 1 &&
             fread(bminb, 4, (size_t)c0 + 1, f) == (size_t)c0 + 1 &&
             fread(count, 4, WMAX, f) == WMAX;
        fclose(f);
        if (!ok) {
            fprintf(stderr, "short checkpoint\n");
            return 2;
        }
        for (uint32_t w = 0; w < WMAX; w++)
            if (count[w])
                nz[w >> 6] |= 1ull << (w & 63);
        fprintf(stderr, "resumed at m-block %d with %u intervals\n", c0, n);
    } else {
        addint(0, 0, 0);
        bfirst[0] = 0;
        bfirst[1] = 1;             /* block 1 starts empty until swept */
        bminb[0] = 0;
    }
    time_t tsave = time(NULL);

    for (int32_t c = c0; c <= cmax; c++) {
        /* intervals of block c are complete; block c+1 is filled now */
        bfirst[c + 1] = nint;
        bfirst[c + 2] = nint;
        int32_t lo = 0;
        int have = 0;
        for (int32_t a1 = 0; 2 * a1 <= c; a1++) {
            int32_t a2 = c - a1;
            if (bfirst[a1] == bfirst[a1 + 1] || bfirst[a2] == bfirst[a2 + 1])
                continue;
            int32_t x = bminb[a1] + bminb[a2] - 1;
            if (!have || x < lo)
                lo = x;
            have = 1;
        }
        if (!have)
            continue;
        uint64_t range = (uint64_t)(1 - lo);   /* offsets 0..-lo for b<=0 */
        if (range + 1 > hcap) {
            hcap = range + 1;
            hist = realloc(hist, hcap * sizeof *hist);
            pos = realloc(pos, hcap * sizeof *pos);
        }
        memset(hist, 0, (range + 1) * sizeof *hist);
        uint64_t nev = enumerate(c, lo, hist, NULL, NULL, 0);
        if (nev > evcap) {
            evcap = nev + nev / 4;
            ev = realloc(ev, evcap * sizeof *ev);
            if (!ev) {
                fprintf(stderr, "out of memory for %llu events\n",
                        (unsigned long long)nev);
                return 2;
            }
        }
        uint64_t acc = 0;
        int32_t bmin = 1, bmax = -(1 << 30);
        for (uint64_t o = 0; o <= range; o++) {
            pos[o] = acc;
            if (hist[o]) {
                int32_t b = (int32_t)o + lo;
                if (bmin == 1)
                    bmin = b;
                bmax = b;
            }
            acc += hist[o];
        }
        if (bmax > 0) {
            fprintf(stderr, "event with b > 0 at block %d\n", c);
            return 2;
        }
        enumerate(c, lo, hist, pos, ev, 1);
        total += nev;
        if (nev) {
            if (prevc >= 0) {
                int64_t x = (int64_t)prevbmax - bmin;
                int64_t t = x >= 0 ? x / (c - prevc) + 1 : 1;
                if (t > torder)
                    torder = t;
            }
            prevc = c;
            prevbmax = bmax;
        }
        /* sweep */
        uint64_t i = 0;
        uint32_t cur = iv[nint - 1];
        int32_t minzero = -1;
        for (uint64_t o = 0; o <= range; o++) {
            uint64_t end = pos[o];
            if (i == end)
                continue;
            for (; i < end; i++)
                apply(ev[i]);
            int32_t b = (int32_t)o + lo;
            if (minzero < 0 || count[0] < (uint32_t)minzero)
                minzero = (int32_t)count[0];
            if (nm && count[0] <= 1)
                fprintf(nm, "m (%d, %d) equal-value pairs %u\n", c, b,
                        count[0]);
            uint32_t g = mex();
            if (g != cur) {
                addint(c + 1, b, g);
                if (bfirst[c + 1] == nint - 1 || b < bminb[c + 1])
                    bminb[c + 1] = b;
                cur = g;
                if (g == 0) {
                    nzero++;
                    printf("ZERO n = (%d, %d) = %dk%+d  [zero interval %u]\n",
                           c + 1, b, c + 1, b, nzero);
                    fflush(stdout);
                }
            }
        }
        bfirst[c + 2] = nint;
        if (savefile && (c == cmax || time(NULL) - tsave >= savesec)) {
            /* state before m-block c+1: intervals, blocks, counts */
            char tmp[4096];
            snprintf(tmp, sizeof tmp, "%s.tmp", savefile);
            FILE *f = fopen(tmp, "wb");
            int32_t cn = c + 1;
            fwrite(&cn, 4, 1, f);
            fwrite(&nint, 4, 1, f);
            fwrite(&nzero, 4, 1, f);
            fwrite(&prevc, 4, 1, f);
            fwrite(&prevbmax, 4, 1, f);
            fwrite(&torder, 8, 1, f);
            fwrite(&total, 8, 1, f);
            fwrite(ia, 4, nint, f);
            fwrite(ib, 4, nint, f);
            fwrite(iv, 4, nint, f);
            fwrite(bfirst, 4, (size_t)cn + 1, f);
            fwrite(bminb, 4, (size_t)cn + 1, f);
            fwrite(count, 4, WMAX, f);
            if (fclose(f) == 0)
                rename(tmp, savefile);
            tsave = time(NULL);
        }
        if (!quiet && (c + 1) % 100 == 0)
            fprintf(stderr, "block %d: %u intervals, %llu events, T_order %lld,"
                    " min equal-pairs %d, %lds\n", c, nint,
                    (unsigned long long)total, (long long)torder, minzero,
                    (long)(time(NULL) - t0));
        if (nm && (c + 1) % 100 == 0) {
            fprintf(nm, "T_order through m-block %d = %lld\n", c,
                    (long long)torder);
            fflush(nm);
        }
    }
    /* Lemma 1 check on every interval start other than (0,0) */
    uint32_t bad = 0;
    for (uint32_t i = 1; i < nint; i++)
        if (ib[i] > 0 || ia[i] + 2 * ib[i] < 1)
            bad++;
    printf("DONE m-blocks 0..%d intervals %u zero_intervals %u events %llu "
           "T_order %lld lemma1_violations %u seconds %ld\n", cmax, nint,
           nzero, (unsigned long long)total, (long long)torder, bad,
           (long)(time(NULL) - t0));
    if (outfile) {
        FILE *f = fopen(outfile, "w");
        for (uint32_t i = 0; i < nint; i++)
            fprintf(f, "%d %d %u\n", ia[i], ib[i], iv[i]);
        fclose(f);
    }
    if (nm) {
        fprintf(nm, "T_order through m-block %d = %lld\n", cmax,
                (long long)torder);
        fclose(nm);
    }
    return 0;
}
