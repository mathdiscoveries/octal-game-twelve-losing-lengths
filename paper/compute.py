#!/usr/bin/env python3
"""Hermetic exact recomputation for Flammenkamp's twelve losing lengths (.0^{k-1}7).

Standard library only; reads no file.  Every number the manuscript prints is
emitted through `ouropen_emit.Emitter`.  Sections:

1. Block-by-block symbolic-interval Sprague-Grundy sweeps with k kept as a
   symbol: M = 70 (zero-pruning all-pairs scan), M = 180 and M = 360
   (block-indexed scan), recording the comparison threshold T(M) and
   checking b <= 0, a + 2b >= 1 and T(M) <= floor(M/2) at every block.
2. An independent piece-by-piece verifier of the finished M = 70 run list
   and four planted faults (negative mutations) that it must reject.
3. Direct concrete evaluation of the mex recurrence for k = 2..66: the
   k = 4 game tree (no nimbers, no xor), the k = 2 and k = 3 failures, the
   twelve forms for k = 4..66, run-by-run comparison with the symbolic
   pattern for k = 20..60, the companions 8, 16, 32, 64, 128, the candidate
   parity lemma, and the thirteenth losing lengths of Table 1.
4. Verbatim execution of the Box 1 snippet of Section 1.

`figures/make_hero.py` and `figures/make_runs_and_thresholds.py` import
this module as `compute`; `TWELVE_FORMS`, `COMPANIONS`, `concrete_grundy`
and `symbolic_grundy` are their interface.
"""

from __future__ import annotations

# Standard Library
import bisect
from functools import lru_cache

# First Party
from ouropen_emit import Emitter, format_tex_int

TWELVE_FORMS: tuple[tuple[int, int], ...] = (
    (3, -1), (5, -1), (9, -3), (13, -5), (17, -5), (21, -7),
    (29, -9), (33, -11), (41, -11), (49, -13), (65, -19), (69, -19),
)

# (target nimber, alpha, beta, largest failing k): first n with G_k(n) = v
# is alpha*k - beta for every k > largest failing k.
COMPANIONS: tuple[tuple[int, int, int, int], ...] = (
    (8, 20, 5, 2),
    (16, 40, 10, 4),
    (32, 87, 23, 7),
    (64, 178, 57, 13),
    (128, 358, 109, 22),
)

M_MAIN = 70            # horizon of Theorem 1 (n < 70k)
M_MID = 180            # companions 32 and 64
M_WIDE = 360           # companion 128 and Figure 2
K_CONC_MAX = 66        # direct evaluation for k = 2..66
K_PATTERN = (20, 60)   # run-by-run comparison with the M = 70 pattern
K_EXTRA_MAX = 40       # extra losing lengths below 72k, parity lemma
K_128_MAX = 32         # direct check of companion 128
K_TABLE = (4, 12)      # Table 1 rows
J13_CAP = 20000        # search cap for the thirteenth losing length
T_MUTANT = 21          # lowered threshold planted in mutation 4
TREE_N_MAX = 24        # k = 4 single-row game-tree check, n = 0..24
TREE_PAIR_MAX = 20     # k = 4 two-row game-tree check, rows <= 20


# --- Section 1: symbolic-interval engine -----------------------------------

def cmp_threshold(p: tuple[int, int], q: tuple[int, int]) -> int:
    """Least T >= 0 with E_k(p) < E_k(q) for every k > T, given p < q."""
    a1, b1 = p
    a2, b2 = q
    assert (a1, b1) < (a2, b2)
    if a1 == a2:
        return 0
    diff_b = b1 - b2
    if diff_b < 0:
        return 0
    return diff_b // (a2 - a1)


def symbolic_grundy(
    M: int,
) -> tuple[list[tuple[tuple[int, int], int]], int, list[tuple[int, int]]]:
    """Symbolic Sprague-Grundy runs on [0, M*k) and the recorded T(M).

    Returns the runs `((a, b), value)` (start a*k + b), the maximum
    comparison threshold, and the history `(c, T)` of the running
    threshold after each horizon c = 1..M.
    """
    starts: list[tuple[int, int]] = [(0, 0), (1, 0)]
    vals: list[int] = [0]
    max_T = 0
    t_history: list[tuple[int, int]] = [(1, 0)]
    by_a: dict[int, list[int]] = {0: [0]}
    a_keys: list[int] = [0]
    # Least b among run starts with a given a, and least b-sum over
    # unordered pairs of a-keys with a given a-sum: the block-indexed scan
    # records every pruned pair (a1 + a2 >= c + 1) against (c, 0), and the
    # largest of those thresholds is attained at the least b-sum.
    min_b: dict[int, int] = {0: 0}
    min_pair_b: dict[int, int] = {0: 0}

    def note_start(a: int, b: int) -> None:
        if a in min_b and min_b[a] <= b:
            return
        min_b[a] = b
        for a2, b2 in min_b.items():
            cand = b + b2
            s = a + a2
            if s not in min_pair_b or cand < min_pair_b[s]:
                min_pair_b[s] = cand

    def record(p: tuple[int, int], q: tuple[int, int]) -> None:
        nonlocal max_T
        t = cmp_threshold(p, q)
        if t > max_T:
            max_T = t

    for c in range(1, M):
        lo_blk = (c - 1, 0)
        hi_blk = (c, 0)
        events: list[tuple[tuple[int, int], int, int]] = []

        if M <= 75:
            pairs = [(i, j) for i in range(len(vals))
                     for j in range(i, len(vals))]
        else:
            for s_a, s_b in min_pair_b.items():
                if s_a >= c + 1:
                    record(hi_blk, (s_a, s_b))
            pairs = []
            for a1 in a_keys:
                if a1 > c:
                    break
                list1 = by_a[a1]
                for a2 in range(max(a1, c - 3 - a1), c - a1 + 1):
                    list2 = by_a.get(a2)
                    if not list2:
                        continue
                    if a1 == a2:
                        pairs.extend((i, j) for p1, i in enumerate(list1)
                                     for j in list1[p1:])
                    else:
                        pairs.extend((i, j) for i in list1 for j in list2)

        # Inline cmp_threshold(p, q) = (b_p - b_q) // (a_q - a_p) when
        # a_p < a_q and b_p >= b_q, else 0 (the hot loop of the sweep).
        mt = max_T
        la, ha = c - 1, c
        for i, j in pairs:
            ei0, ei1 = starts[i], starts[i + 1]
            ej0, ej1 = starts[j], starts[j + 1]
            pa, pb = ei0[0] + ej0[0], ei0[1] + ej0[1]
            qa, qb = ei1[0] + ej1[0], ei1[1] + ej1[1] - 1
            p_in = (pa, pb)
            p_out = (qa, qb)
            if p_out <= lo_blk:
                if p_out < lo_blk and qa != la and qb >= 0:
                    t = qb // (la - qa)
                    if t > mt:
                        mt = t
                continue
            if hi_blk <= p_in:
                if hi_blk < p_in and pa != ha and pb <= 0:
                    t = -pb // (pa - ha)
                    if t > mt:
                        mt = t
                continue
            if p_in < lo_blk:
                if pa != la and pb >= 0:
                    t = pb // (la - pa)
                    if t > mt:
                        mt = t
                s_ev = lo_blk
            else:
                if lo_blk < p_in and pa != la and pb <= 0:
                    t = -pb // (pa - la)
                    if t > mt:
                        mt = t
                s_ev = p_in
            if p_out < hi_blk:
                if qa != ha and qb >= 0:
                    t = qb // (ha - qa)
                    if t > mt:
                        mt = t
                e_ev = p_out
            else:
                if hi_blk < p_out and qa != ha and qb <= 0:
                    t = -qb // (qa - ha)
                    if t > mt:
                        mt = t
                e_ev = hi_blk
            xv = vals[i] ^ vals[j]
            events.append((s_ev, 1, xv))
            if e_ev < hi_blk:
                events.append((e_ev, -1, xv))
        max_T = mt

        events.sort(key=lambda item: item[0])
        distinct: list[tuple[int, int]] = []
        counts: dict[int, int] = {}
        pieces: list[tuple[tuple[int, int], int]] = []
        idx = 0
        n_ev = len(events)
        if n_ev == 0 or events[0][0] > lo_blk:
            if n_ev > 0:
                record(lo_blk, events[0][0])
            pieces.append(((c, 0), 0))
            distinct.append(lo_blk)
        while idx < n_ev:
            pos = events[idx][0]
            if distinct and distinct[-1] < pos:
                record(distinct[-1], pos)
            distinct.append(pos)
            while idx < n_ev and events[idx][0] == pos:
                _, delta, xv = events[idx]
                nv = counts.get(xv, 0) + delta
                if nv == 0:
                    del counts[xv]
                else:
                    counts[xv] = nv
                idx += 1
            g = 0
            while g in counts:
                g += 1
            if not pieces or pieces[-1][1] != g:
                pieces.append(((pos[0] + 1, pos[1]), g))
        if distinct and distinct[-1] < hi_blk:
            record(distinct[-1], hi_blk)

        starts.pop()
        for p_start, p_val in pieces:
            if vals and vals[-1] == p_val:
                continue
            assert p_start[1] <= 0 and p_start[0] + 2 * p_start[1] >= 1, (
                f'breakpoint invariant violated at {p_start}')
            if starts:
                record(starts[-1], p_start)
                assert (p_start[0] <= starts[-1][0] + 1
                        or starts[-1] == (0, 0))
            by_a.setdefault(p_start[0], []).append(len(vals))
            if p_start[0] not in a_keys:
                bisect.insort(a_keys, p_start[0])
            note_start(*p_start)
            starts.append(p_start)
            vals.append(p_val)

        record(starts[-1], (c + 1, 0))
        starts.append((c + 1, 0))
        t_history.append((c + 1, max_T))

    runs = [(starts[i], vals[i]) for i in range(len(vals))]
    return runs, max_T, t_history


# --- Section 2: independent certificate verifier ---------------------------

def verify_symbolic_certificate(
    runs: list[tuple[tuple[int, int], int]], M: int, T_claim: int,
) -> tuple[bool, str, int]:
    """Check a finished run list on [0, M*k) for every k > T_claim.

    Returns (ok, message, location); location is the breakpoint index or
    the block at which a fault is caught, or the last block re-evaluated
    when the list is valid.
    """
    if not runs or runs[0] != ((0, 0), 0):
        return False, 'first run is not ((0, 0), 0)', 0
    starts = [r[0] for r in runs] + [(M, 0)]
    vals = [r[1] for r in runs]
    for i in range(len(starts) - 1):
        if not starts[i] < starts[i + 1]:
            return False, (f'non-lexicographic breakpoints at {i}: '
                           f'{starts[i]} >= {starts[i + 1]}'), i
        if cmp_threshold(starts[i], starts[i + 1]) > T_claim:
            return False, f'breakpoint order fails at {i}', i
    if starts[1] != (1, 0):
        return False, 'block 0 does not end at (1, 0)', 0

    for c in range(1, M):
        lo_blk = (c - 1, 0)
        hi_blk = (c, 0)
        prev = [i for i in range(len(vals)) if starts[i] < hi_blk]
        events: list[tuple[tuple[int, int], int, int]] = []
        for pos_i, i in enumerate(prev):
            ei0, ei1 = starts[i], min(starts[i + 1], hi_blk)
            for j in prev[pos_i:]:
                ej0, ej1 = starts[j], min(starts[j + 1], hi_blk)
                p_in = (ei0[0] + ej0[0], ei0[1] + ej0[1])
                p_out = (ei1[0] + ej1[0], ei1[1] + ej1[1] - 1)
                if p_out <= lo_blk:
                    if p_out < lo_blk and cmp_threshold(p_out, lo_blk) > T_claim:
                        return False, f'threshold exceeded in block {c}', c
                    continue
                if hi_blk <= p_in:
                    if hi_blk < p_in and cmp_threshold(hi_blk, p_in) > T_claim:
                        return False, f'threshold exceeded in block {c}', c
                    continue
                if p_in < lo_blk and cmp_threshold(p_in, lo_blk) > T_claim:
                    return False, f'threshold exceeded in block {c}', c
                if lo_blk < p_in and cmp_threshold(lo_blk, p_in) > T_claim:
                    return False, f'threshold exceeded in block {c}', c
                if p_out < hi_blk and cmp_threshold(p_out, hi_blk) > T_claim:
                    return False, f'threshold exceeded in block {c}', c
                if hi_blk < p_out and cmp_threshold(hi_blk, p_out) > T_claim:
                    return False, f'threshold exceeded in block {c}', c
                s_ev = lo_blk if p_in < lo_blk else p_in
                e_ev = p_out if p_out < hi_blk else hi_blk
                xv = vals[i] ^ vals[j]
                events.append((s_ev, 1, xv))
                if e_ev < hi_blk:
                    events.append((e_ev, -1, xv))
        events.sort(key=lambda item: item[0])
        counts: dict[int, int] = {}
        computed: list[tuple[tuple[int, int], int]] = []
        last_pos = None
        idx = 0
        n_ev = len(events)
        if n_ev == 0 or events[0][0] > lo_blk:
            computed.append(((c, 0), 0))
            last_pos = lo_blk
        while idx < n_ev:
            pos = events[idx][0]
            if last_pos is not None and last_pos < pos:
                if cmp_threshold(last_pos, pos) > T_claim:
                    return False, f'event order threshold exceeded in block {c}', c
            last_pos = pos
            while idx < n_ev and events[idx][0] == pos:
                _, delta, xv = events[idx]
                nv = counts.get(xv, 0) + delta
                if nv == 0:
                    del counts[xv]
                else:
                    counts[xv] = nv
                idx += 1
            g = 0
            while g in counts:
                g += 1
            if not computed or computed[-1][1] != g:
                computed.append(((pos[0] + 1, pos[1]), g))
        claimed: list[tuple[tuple[int, int], int]] = []
        for i in range(len(vals)):
            s0, s1 = starts[i], starts[i + 1]
            if s1 <= (c, 0) or s0 >= (c + 1, 0):
                continue
            clipped = (c, 0) if s0 < (c, 0) else s0
            if not claimed or claimed[-1][1] != vals[i]:
                claimed.append((clipped, vals[i]))
        if computed != claimed:
            return False, f'block {c} mismatch', c
        last = c
    return True, 'VALID', last


# --- Section 3: direct concrete evaluation ----------------------------------

class GrundyRow:
    """G_k(0..n) straight from (1)-(2), kept as ints plus a low-byte copy.

    For each n the options G(a) xor G(m - a), 0 <= a <= m/2, m = n - k,
    have their low bytes formed at once by one big-integer xor of
    lo[0..h] against lo[m], lo[m - 1], ..., lo[m - h].  The few positions
    a where G(a) or G(m - a) is at least 256 (indices kept in `big`) are
    evaluated exactly, and their misleading low bytes are discounted, so
    the mex below is the exact mex of the full option set.
    """

    def __init__(self, k: int):
        self.k = k
        self.vals: list[int] = []
        self.lo = bytearray()
        self.big: list[int] = []

    def extend(self, limit: int) -> list[int]:
        """Extend the row through n = `limit`; return `vals`."""
        k, vals, lo, big = self.k, self.vals, self.lo, self.big
        fb = int.from_bytes
        for n in range(len(vals), limit + 1):
            v = 0
            if n >= k:
                m = n - k
                h = m // 2
                tail = lo[m:m - h - 1:-1] if m - h - 1 >= 0 else lo[m::-1]
                opts = (fb(lo[:h + 1], 'big') ^ fb(tail, 'big')).to_bytes(
                    h + 1, 'big')
                hits = set()
                for j in big:
                    if j > m:
                        break
                    if j <= h:
                        hits.add(j)
                    if j >= m - h:
                        hits.add(m - j)
                fake: dict[int, int] = {}
                high = set()
                for a in hits:
                    x = vals[a] ^ vals[m - a]
                    if x >= 256:
                        high.add(x)
                        fake[x & 255] = fake.get(x & 255, 0) + 1
                while True:
                    if v < 256:
                        f = fake.get(v, 0)
                        present = v in opts and (f == 0 or opts.count(v) > f)
                    else:
                        present = v in high
                    if not present:
                        break
                    v += 1
            vals.append(v)
            lo.append(v & 255)
            if v >= 256:
                big.append(n)
        return vals


def concrete_grundy(k: int, limit: int) -> list[int]:
    """Sprague-Grundy values G_k(0..limit) straight from (1)-(2)."""
    return GrundyRow(k).extend(limit)


def runs_of(g: list[int], end: int) -> list[tuple[int, int]]:
    """Maximal constant runs (start, value) of G on [0, end)."""
    out = [(0, g[0])]
    for n in range(1, end):
        if g[n] != g[n - 1]:
            out.append((n, g[n]))
    return out


def game_tree_checks(k: int) -> tuple[int, int, int, int]:
    """Plain game-tree search (no nimbers, no xor) against G_k.

    Returns (largest single row checked, largest two-row length,
    number of unordered two-row pairs, number of first moves from 3k - 1).
    """
    def moves(rows: tuple[int, ...]) -> set[tuple[int, ...]]:
        out = set()
        for i, length in enumerate(rows):
            rest = rows[:i] + rows[i + 1:]
            for a in range(length - k + 1):
                parts = [p for p in (a, length - k - a) if p >= k]
                out.add(tuple(sorted(rest + tuple(parts))))
        return out

    @lru_cache(maxsize=None)
    def wins(rows: tuple[int, ...]) -> bool:
        return any(not wins(nxt) for nxt in moves(rows))

    g = concrete_grundy(k, TREE_N_MAX)
    for n in range(TREE_N_MAX + 1):
        pos = (n,) if n >= k else ()
        assert (not wins(pos)) == (g[n] == 0)
    pairs = 0
    for x in range(TREE_PAIR_MAX + 1):
        for y in range(x, TREE_PAIR_MAX + 1):
            pos = tuple(sorted(p for p in (x, y) if p >= k))
            assert (not wins(pos)) == (g[x] == g[y])
            pairs += 1
    n0 = 3 * k - 1
    first_moves = 0
    for a in range(n0 - k + 1):
        left, right = a, n0 - k - a
        assert (left >= k) + (right >= k) == 1
        pos = tuple(sorted(p for p in (left, right) if p >= k))
        assert wins(pos)
        after = tuple(sorted(p for p in (min(left, right), max(left, right) - k)
                             if p >= k))
        assert after == () and not wins(after)
        first_moves += 1
    return TREE_N_MAX, TREE_PAIR_MAX, pairs, first_moves


def first_index(g: list[int], v: int) -> int | None:
    try:
        return g.index(v)
    except ValueError:
        return None


def tex_list(xs: list[int]) -> str:
    return ', '.join(format_tex_int(x) for x in xs)


def dec(x: float, places: int) -> str:
    return f'{x:.{places}f}'


# --- Section 4: Box 1 snippet, executed verbatim ----------------------------

def run_box1() -> None:
    def g_seq(k, N):
        G = [0] * N
        for n in range(k, N):
            s = {G[a] ^ G[n - k - a] for a in range((n - k) // 2 + 1)}
            G[n] = next(v for v in range(len(s) + 1) if v not in s)
        return G
    F = [(3,1),(5,1),(9,3),(13,5),(17,5),(21,7),
         (29,9),(33,11),(41,11),(49,13),(65,19),(69,19)]
    for k in range(4, 9):
        G = g_seq(k, 70 * k)
        L = [n for n in range(k, 70 * k) if G[n] == 0]
        assert L[:12] == [a * k - b for a, b in F]


# --- Driver -----------------------------------------------------------------

def section_symbolic(e: Emitter) -> dict:
    print('=== Section 1: Symbolic-interval Sprague-Grundy engine (all k) ===')
    runs70, T70, hist70 = symbolic_grundy(M_MAIN)
    zeros70 = [pos for pos, val in runs70 if val == 0]
    e.check('m70_zero_runs', zeros70 == [(0, 0)] + list(TWELVE_FORMS))
    tight = [pos for pos, _ in runs70
             if pos != (0, 0) and pos[0] + 2 * pos[1] == 1]
    e.check('m70_tight_phi', tight == [(1, 0), (3, -1)])
    e.check('m70_half_bound', all(t <= m // 2 for m, t in hist70))
    e.check('m70_zero_singletons', all(
        runs70[i + 1][0] == (p[0], p[1] + 1)
        for i, (p, v) in enumerate(runs70) if v == 0 and p != (0, 0)))
    e.check('m70_counts', len(runs70) == 175 and T70 == 27)
    m70 = hist70[-1][0]
    e.emit('m_main', M_MAIN, note='input_param:horizon M of Theorem 1')
    e.emit('runs70', len(runs70), note='Symbolic runs on [0, 70k)')
    e.emit('t70', T70, note='Recorded threshold T(70)')
    e.emit('t70_half', m70 // 2, note='floor(70/2), the Theorem 5 bound')
    e.emit('ksym_min', T70 + 1, note='Python symbolic route: every k >= T(70)+1')
    e.emit('n_forms', len(zeros70) - 1, note='Nontrivial zero runs below 70k')
    head = ',\\ '.join(f'(({a}, {b}), {v})' for (a, b), v in runs70[:10])
    e.emit('first_ten_runs', head, tex=head, auxiliary=True,
           note='First ten runs ((a, b), v)')
    print(f'M = {M_MAIN}: {len(runs70)} runs, T = {T70} (<= {m70 // 2}), '
          f'zeros = 1 trivial + {len(zeros70) - 1} forms, '
          f'tight phi = 1 at {tight}')
    print(f'  first 10 runs: {runs70[:10]}')
    print(f'  losing forms: {zeros70[1:]}')

    runs180, T180, hist180 = symbolic_grundy(M_MID)
    h180 = dict(hist180)
    e.check('m180_zeros', [p for p, v in runs180 if v == 0]
            == [(0, 0)] + list(TWELVE_FORMS))
    e.check('m180_half_bound', all(t <= m // 2 for m, t in hist180))
    e.check('m180_counts', len(runs180) == 832 and T180 == 66)
    e.check('m180_prefix_t70', h180[M_MAIN] == T70)
    e.emit('m_mid', M_MID, note='input_param:companion horizon M = 180')
    e.emit('runs180', len(runs180), note='Symbolic runs on [0, 180k)')
    e.emit('t180', T180, note='Recorded threshold T(180)')
    e.emit('t180_half', hist180[-1][0] // 2, note='floor(180/2)')
    print(f'M = {M_MID}: {len(runs180)} runs, T = {T180} '
          f'(<= {hist180[-1][0] // 2})')

    runs360, T360, hist360 = symbolic_grundy(M_WIDE)
    h360 = dict(hist360)
    e.check('m360_zeros', [p for p, v in runs360 if v == 0]
            == [(0, 0)] + list(TWELVE_FORMS))
    e.check('m360_half_bound', all(t <= m // 2 for m, t in hist360))
    e.check('m360_prefix', all(h360[m] == h180[m] for m in h180))
    e.check('m360_counts', len(runs360) == 2681 and T360 == 130)
    bps = [p for p, _ in runs360 if p != (0, 0)]
    e.check('m360_wedge', all(b <= 0 and a + 2 * b >= 1 for a, b in bps))
    slope = max(-b / a for a, b in bps)
    m360 = hist360[-1][0]
    e.emit('m_wide', M_WIDE, note='input_param:companion horizon M = 360')
    e.emit('runs360', len(runs360), note='Symbolic runs on [0, 360k)')
    e.emit('t360', T360, note='Recorded threshold T(360)')
    e.emit('t360_half', m360 // 2, note='floor(360/2)')
    e.emit('bp360', len(bps), note='Non-origin breakpoints at M = 360')
    e.emit('t360_ratio', dec(T360 / m360, 4), tex=dec(T360 / m360, 4),
           note='T(360)/360')
    e.emit('slope360', dec(slope, 4), tex=dec(slope, 4),
           note='max -b/a over non-origin breakpoints at M = 360')

    first_sym: dict[int, tuple[int, int]] = {}
    for pos, val in runs360:
        if val in (8, 16, 32, 64, 128) and val not in first_sym:
            first_sym[val] = pos
    for v, a, b, _ in COMPANIONS:
        e.check(f'sym_first_{v}', first_sym[v] == (a, -b))
    horizons = {v: first_sym[v][0] + 1 for v in (8, 16, 32, 64)}
    horizons[128] = m360
    thr = {v: h360[horizons[v]] for v in horizons}
    for v in (8, 16, 32, 64):
        e.emit(f'h{v}', horizons[v], note=f'Block a + 1 holding first {v}')
        e.emit(f'thr{v}', thr[v], note=f'T(a + 1) for first {v}')
    e.emit('comp128_kmin', T360 + 1, note='Symbolic route for 128: k > T(360)')
    print(f'M = {M_WIDE}: {len(runs360)} runs, T = {T360} (<= {m360 // 2}), '
          f'T(M)/M = {T360 / m360:.4f}, max -b/a = {slope:.4f}')
    print('  intermediate thresholds T(21, 41, 70, 88, 179) = '
          f'{tuple(h360[m] for m in (21, 41, 70, 88, 179))}')
    print(f'  symbolic first occurrences: {first_sym}')
    return {'runs70': runs70, 'T70': T70, 'T180': T180, 'T360': T360,
            'h360': h360, 'horizons': horizons, 'thr': thr,
            'first_sym': first_sym}


def section_verifier(e: Emitter, sym: dict) -> None:
    print('\n=== Section 2: Independent certificate verifier and planted faults ===')
    runs70, T70 = sym['runs70'], sym['T70']
    ok, msg, last_block = verify_symbolic_certificate(runs70, M_MAIN, T70)
    e.check('verifier_accepts_m70', ok, msg)
    e.emit('verify_last_block', last_block,
           note='Verifier re-evaluates blocks c = 1..M-1')
    print(f'verifier on M = {M_MAIN} ({len(runs70)} runs, T = {T70}): {msg}')

    mutants = []
    m1 = list(runs70)
    i69 = m1.index(((69, -19), 0))
    m1[i69] = ((69, -18), 0)
    mutants.append(('shift (69, -19) -> (69, -18)', m1, T70))
    m2 = list(runs70)
    i3 = m2.index(((3, -1), 0))
    m2[i3] = ((3, -1), 1)
    mutants.append(('flip G(3k-1) from 0 to 1', m2, T70))
    m3 = list(runs70)
    i5 = m3.index(((5, -1), 0))
    m3[i5] = ((5, -2), 0)
    mutants.append(('shift (5, -1) -> (5, -2)', m3, T70))
    mutants.append((f'lower T from {T70} to {T_MUTANT}', list(runs70),
                    T_MUTANT))
    caught = 0
    where = []
    for label, runs, t_claim in mutants:
        ok_m, msg_m, loc = verify_symbolic_certificate(runs, M_MAIN, t_claim)
        e.check(f'mutant_rejected_{caught + 1}', not ok_m, label)
        caught += 1
        where.append(loc)
        print(f'  mutation {caught} ({label}) caught: {msg_m}')
    e.check('mutation_locations', where == [169, 2, 4, 57])
    e.emit_ratio('mutations', caught, len(mutants), sep='/',
                 note='Planted faults rejected')
    e.emit('mut1_bp', where[0], note='Mutation 1 caught at breakpoint index')
    e.emit('mut2_block', where[1], note='Mutation 2 caught at block')
    e.emit('mut3_block', where[2], note='Mutation 3 caught at block')
    e.emit('mut4_block', where[3], note='Mutation 4 caught at block')
    e.emit('t_mutant', T_MUTANT, note='input_param:lowered threshold of mutation 4')
    sym['caught'] = caught
    sym['n_mutants'] = len(mutants)


def section_concrete(e: Emitter, sym: dict) -> None:
    print('\n=== Section 3: Direct concrete evaluation (k = 2..66) ===')
    runs70, horizons = sym['runs70'], sym['horizons']
    tree_n, tree_xy, pairs, first_moves = game_tree_checks(4)
    e.emit('tree_n_max', tree_n, note='input_param:k = 4 single rows n = 0..24')
    e.emit('tree_pair_max', tree_xy, note='input_param:k = 4 two rows <= 20')
    e.emit('tree_pairs', pairs, note='Unordered two-row pairs checked, k = 4')
    e.emit('tree_first_moves', first_moves, note='First moves from 3k - 1 = 11')
    print(f'k = 4 game tree vs G_4: n = 0..{tree_n}, {pairs} pairs '
          f'(rows <= {tree_xy}), {first_moves} first moves from 11: PASS')

    k_lo, k_hi = K_TABLE
    pat_lo, pat_hi = K_PATTERN
    matched = []
    extra: list[tuple[int, int]] = []
    run_counts: dict[int, int] = {}
    mismatch_k: list[int] = []
    comp_fail: dict[int, list[int]] = {v: [] for v, _, _, _ in COMPANIONS}
    j13: dict[int, int | None] = {}
    table_rows: list[list[int]] = []
    parity_checked = 0
    k22_witness = None
    for k in range(2, K_CONC_MAX + 1):
        if k <= K_128_MAX:
            lim = M_WIDE * k
        else:
            lim = (horizons[64]) * k
        row = GrundyRow(k)
        g = row.extend(lim)
        losers = [n for n in range(k, len(g)) if g[n] == 0]
        if k == 2:
            k2 = losers[:12]
            e.check('k2_list', k2 == [5, 9, 15, 21, 25, 29, 35, 39, 43, 55,
                                      59, 63])
        elif k == 3:
            k3 = losers[:12]
            e.check('k3_list', k3 == [8, 14, 24, 32, 34, 46, 56, 66, 78, 88,
                                      100, 112])
        else:
            expected = [a * k + b for a, b in TWELVE_FORMS]
            e.check(f'twelve_k{k}', losers[:12] == expected)
            matched.append(k)
            if k <= K_EXTRA_MAX:
                below72 = [n for n in losers if n < 72 * k]
                extra.extend((k, n) for n in below72[12:])
                for n in below72:
                    if n < M_MAIN * k:
                        m = n - k
                        assert m % 2 == 1 and g[(m - 1) // 2] != g[(m + 1) // 2]
                        parity_checked += 1
            if k == 4:
                e.check('g4_opening', list(g[:21]) == [
                    0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 0, 3, 3, 3, 1, 1, 1, 1, 0, 4])
            if k_lo <= k <= k_hi:
                if len(losers) <= 12:
                    row.extend(J13_CAP)
                    losers = [n for n in range(k, len(g)) if g[n] == 0]
                j13[k] = losers[12] if len(losers) > 12 and losers[12] <= J13_CAP else None
                table_rows.append(expected)
        if pat_lo <= k <= pat_hi:
            conc = runs_of(g, M_MAIN * k)
            run_counts[k] = len(conc)
            sym_eval = [(a * k + b, v) for (a, b), v in runs70]
            if conc != sym_eval:
                mismatch_k.append(k)
        if k == 22:
            bad = []
            ends = [a * k + b for (a, b), _ in runs70[1:]] + [M_MAIN * k]
            for ((a, b), v), end in zip(runs70, ends):
                for n in range(max(0, a * k + b), min(end, M_MAIN * k)):
                    if g[n] != v:
                        bad.append((n, g[n], v))
            k22_witness = max(bad)
        for v, a, b, cut in COMPANIONS:
            if v == 128 and k > K_128_MAX:
                continue
            actual = first_index(g, v)
            pred = a * k - b
            if k > cut:
                e.check(f'comp{v}_k{k}', actual == pred)
            else:
                e.check(f'comp{v}_fails_k{k}', actual != pred)
                comp_fail[v].append(k)

    e.check('extra_below_72k', extra == [(4, 259), (5, 328)])
    e.check('pattern_mismatch_k', mismatch_k == [20, 21, 22])
    e.check('pattern_runs_k23_60', all(run_counts[k] == 175
                                       for k in range(23, pat_hi + 1)))
    e.check('j13_table', j13 == {4: 259, 5: 328, 6: 1689, 7: 2900, 8: None,
                                 9: None, 10: 1943, 11: 2144, 12: None})
    for v, _, _, cut in COMPANIONS:
        e.check(f'comp{v}_fail_set', comp_fail[v] == list(range(2, cut + 1)))
    e.check('k22_witness', k22_witness == (1539, 23, 18))

    e.emit('kconc_max', K_CONC_MAX, note='input_param:direct evaluation k = 2..66')
    e.emit('n_games', len(matched), note='Games k = 4..66 matching all twelve forms')
    e.emit('k2_list', tex_list(k2), tex=tex_list(k2), auxiliary=True,
           note='First twelve losing lengths, k = 2')
    e.emit('k3_list', tex_list(k3), tex=tex_list(k3), auxiliary=True,
           note='First twelve losing lengths, k = 3')
    e.emit('k2_fifth', k2[4], note='Fifth losing length for k = 2')
    e.emit('k3_fourth', k3[3], note='Fourth losing length for k = 3')
    e.emit('extra_max_k', K_EXTRA_MAX, note='input_param:extra lengths for k = 4..40')
    e.emit('extra_k4', extra[0][1], note='Thirteenth losing length, k = 4')
    e.emit('extra_k5', extra[1][1], note='Thirteenth losing length, k = 5')
    e.emit('extra_k4_ratio', dec(extra[0][1] / extra[0][0], 2),
           tex=dec(extra[0][1] / extra[0][0], 2), note='259/4')
    e.emit('extra_k5_ratio', dec(extra[1][1] / extra[1][0], 1),
           tex=dec(extra[1][1] / extra[1][0], 1), note='328/5')
    e.emit('last_form_k4', table_rows[0][-1], note='69k - 19 at k = 4')
    e.emit('last_form_k5', table_rows[1][-1], note='69k - 19 at k = 5')
    e.emit('parity_checked', parity_checked,
           note='Losing lengths in [k, 70k), k = 4..40, obeying Lemma 3')
    e.emit('pat_lo', pat_lo, note='input_param:pattern comparison from k = 20')
    e.emit('pat_hi', pat_hi, note='input_param:pattern comparison to k = 60')
    e.emit('runs_k20', run_counts[20], note='Concrete runs below 70k, k = 20')
    e.emit('runs_k21', run_counts[21], note='Concrete runs below 70k, k = 21')
    e.emit('runs_k22', run_counts[22], note='Concrete runs below 70k, k = 22')
    e.emit('true_threshold', max(mismatch_k), note='Largest k where the pattern fails')
    e.emit('stable_kmin', max(mismatch_k) + 1, note='Pattern exact for k >= 23')
    e.emit('k22_n', k22_witness[0], note='Last mismatch n at k = 22')
    e.emit('k22_g', k22_witness[1], note='G_22(1539)')
    e.emit('k22_pattern', k22_witness[2], note='Pattern value at 1539, k = 22')
    e.emit('k128_max', K_128_MAX, note='input_param:direct check of 128, k <= 32')
    e.emit('k128_gap_lo', K_128_MAX + 1, note='input_param:first k left to archive')
    for v, _, _, _ in COMPANIONS:
        a_sym, b_sym = sym['first_sym'][v]
        e.emit(f'comp{v}_a', a_sym, note=f'Companion {v}: alpha')
        e.emit(f'comp{v}_b', -b_sym, note=f'Companion {v}: beta')
        e.emit(f'comp{v}_cut', max(comp_fail[v]),
               note=f'Companion {v}: largest failing k')
    e.emit('j13_cap', J13_CAP, note='input_param:thirteenth-length search cap')

    t1 = []
    for k, row in zip(range(k_lo, k_hi + 1), table_rows):
        cells = [f'${k}$'] + [f'${format_tex_int(x)}$' for x in row]
        cells.append(f'${format_tex_int(j13[k])}$' if j13[k] else '---')
        t1.append(' & '.join(cells) + ' \\\\')
    e.emit_table('tab_small_k', '\n'.join(t1))

    t2 = []
    for v, a, b, cut in COMPANIONS:
        hv = sym['horizons'][v]
        t2.append(f'${v}$ & ${a}k - {b}$ & $k > {max(comp_fail[v])}$ & '
                  f'${hv}$ & ${sym["thr"][v]}$ \\\\')
    e.emit_table('tab_companions', '\n'.join(t2))

    print(f'k = 2: {k2} (fails)')
    print(f'k = 3: {k3} (fails)')
    print(f'k = 4..{K_CONC_MAX} ({len(matched)} games): all match the twelve forms')
    print(f'extra losing lengths below 72k, k = 4..{K_EXTRA_MAX}: {extra}')
    print(f'candidate parity lemma: {parity_checked} losing lengths obey it')
    print(f'runs below 70k, k = 20..25: {[run_counts[k] for k in range(20, 26)]}')
    print(f'pattern mismatches for {pat_lo} <= k <= {pat_hi}: {mismatch_k}; '
          f'at k = 22 the last mismatch is n = {k22_witness[0]} '
          f'(G = {k22_witness[1]}, pattern {k22_witness[2]})')
    print(f'failing small k per companion: {comp_fail}')
    print(f'thirteenth losing lengths <= {J13_CAP}, k = 4..12: {j13}')


def main() -> int:
    e = Emitter()
    sym = section_symbolic(e)
    section_verifier(e, sym)
    section_concrete(e, sym)
    print('\n=== Section 4: Box 1 snippet, executed verbatim ===')
    run_box1()
    e.check('box1_snippet', True)
    print('Box 1 snippet (k = 4..8): PASS')
    e.save()
    print(f'\nALL CHECKS PASSED ({sym["caught"]}/{sym["n_mutants"]} '
          'negative mutations caught)')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
