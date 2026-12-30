#!/usr/bin/env python3
"""Zero-dependency finite verification suite for
'The Chromatic Number of Dense Random Regular Graphs'.

Python 3.9+ standard library only (no third-party packages).
Run with assertions enabled: `python3 -B -W error scripts/verify_chi_gnd.py`.

All checks verify exact finite algebraic identities, small-graph enumerations,
LP/certificate structural bounds, exponent margins, and high-precision formula
evaluations. Limiting asymptotic theorems are proved in paper/paper.pdf.
"""
from collections import Counter, defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations, product
from math import ceil, comb, cos, e, exp, factorial, fsum, isclose, log, log1p, sin, sqrt
import random
import time


def pc(x):
    """Python 3.9-compatible population count."""
    return bin(x).count("1")


def close(a, b, tol=1e-10):
    if not isclose(a, b, rel_tol=tol, abs_tol=tol):
        raise AssertionError((a, b))


def subsets(mask):
    full = mask
    while True:
        yield mask
        if not mask:
            return
        mask = (mask - 1) & full


def graph_tools(n):
    pairs = list(combinations(range(n), 2))
    bits = {edge: 1 << i for i, edge in enumerate(pairs)}
    stars = [sum(b for edge, b in bits.items() if v in edge) for v in range(n)]
    inside = [
        sum(b for (u, v), b in bits.items() if (s >> u) & (s >> v) & 1)
        for s in range(1 << n)
    ]
    return pairs, bits, stars, inside


class Space:
    def __init__(self, n):
        self.n = n
        self.vertices = tuple(range(n))
        self.pairs = list(combinations(self.vertices, 2))
        self.every = (1 << len(self.pairs)) - 1
        self.e = {}
        for k, (i, j) in enumerate(self.pairs):
            self.e[i, j] = self.e[j, i] = 1 << k
        self.stars = [
            sum(self.e[i, j] for j in self.vertices if j != i)
            for i in self.vertices
        ]
        self.labels = [[] for _ in range(n + 1)]
        for k in range(1, n + 1):
            for v in combinations(self.vertices, k):
                self.labels[k].append((
                    sum(1 << i for i in v),
                    sum(self.e[p] for p in combinations(v, 2)),
                ))

    def degrees(self, g):
        return tuple(pc(g & star) for star in self.stars)

    def regular(self, d):
        return [g for g in range(self.every + 1) if self.degrees(g) == (d,) * self.n]


def moments(data):
    m = F(sum(data), len(data))
    return m, F(sum(x * x for x in data), len(data)) - m * m


def colour_solver(n, inside, cap):
    @lru_cache(None)
    def solve(g, remaining):
        if not remaining:
            return 0, 0
        anchor = remaining & -remaining
        t = remaining
        best = (n + 1, 0)
        while t:
            if (t & anchor) and pc(t) <= cap and not (g & inside[t]):
                cost, cert = solve(g, remaining ^ t)
                best = min(best, (1 + cost, cert | inside[t]))
            t = (t - 1) & remaining
        return best

    return lambda g: solve(g, (1 << n) - 1)


def bisect_increasing(func, lo, hi, target=0.0):
    assert func(lo) <= target <= func(hi)
    for _ in range(85):
        mid = (lo + hi) / 2
        if func(mid) < target:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


# ---------------------------------------------------------------------------
# Part I: Universal W_1 interpolation, certificates, LP fractional bound,
#         matching score, top counts, and McKay first-moment comparison
# ---------------------------------------------------------------------------

def check_exact_moments_and_switches():
    n = 6
    pairs, bits, stars, inside = graph_tools(n)
    K = len(bits)
    tri = [inside[s] for s in range(1 << n) if pc(s) == 3]
    masks = [inside[7] | inside[56], inside[15] | inside[48], stars[0], inside[3]]
    chi = colour_solver(n, inside, n)
    for d in (2, 3):
        m = n * d // 2
        p = F(d, n - 1)
        q = 1 - p
        sl = [g for g in range(1 << K) if pc(g) == m]
        reg = [g for g in sl if all(pc(g & row) == d for row in stars)]
        assert len(sl) == comb(K, m) and len(reg) == 70
        for gset in (reg, sl):
            for mask in masks:
                r = pc(mask)
                incident = sum(comb(pc(mask & row), 2) for row in stars)
                disjoint = comb(r, 2) - incident
                mean, var = moments([pc(mask & g) for g in gset])
                assert mean == r * p
                if gset is reg:
                    assert var == p * q * (
                        r - F(2 * incident, n - 2) + F(4 * disjoint, (n - 2) * (n - 3))
                    )
                else:
                    assert var == p * q * r * F(K - r, K - 1)
                    assert F(sum(not (mask & g) for g in sl), len(sl)) == F(
                        comb(K - r, m), comb(K, m)
                    )
            count = [sum(not (g & b) for b in tri) for g in gset]
            if gset is sl:
                assert moments(count)[0] == len(tri) * F(comb(K - 3, m), comb(K, m))
            elif d == 2:
                assert moments(count) == (F(12, 7), F(24, 49))
        assert moments([sum(not (g & b) for b in tri) for g in reg])[0] != len(tri) * q ** 3
        regset = set(reg)
        for mask in ((1 << K) - 1, ((1 << K) - 1) ^ inside[7]):
            cnt = Counter()
            for (u, v), pivot in bits.items():
                for perm in permutations(set(range(n)) - {u, v}):
                    verts = (u,) + perm + (v,)
                    paths = [bits[tuple(sorted(uv))] for uv in zip(verts, verts[1:])]
                    if any(not (b & mask) for b in paths):
                        continue
                    cycle = pivot | sum(paths)
                    ones = pivot | paths[1] | paths[3]
                    for g in reg:
                        if (g & cycle) not in (ones, cycle ^ ones):
                            continue
                        image = g ^ cycle
                        assert image in regset and (image ^ cycle) == g
                        assert ((g ^ image) & ~mask) & ~pivot == 0
                        cnt[bool(g & pivot)] += 1
            assert cnt[True] == cnt[False] > 0
        # Verify W1 = sum |CDF_R - CDF_P| = sup over 1-Lipschitz tests on Z
        chi_reg = [chi(g)[0] for g in reg]
        lR = [F(sum(c == k for c in chi_reg), len(reg)) for k in range(n + 1)]
        by_e = [[0] * (n + 1) for _ in range(K + 1)]
        for g in range(1 << K):
            by_e[pc(g)][chi(g)[0]] += 1
        lP = [
            sum(p ** e_cnt * q ** (K - e_cnt) * by_e[e_cnt][k] for e_cnt in range(K + 1))
            for k in range(n + 1)
        ]
        cdf_sum = sum(abs(sum(lR[:k + 1]) - sum(lP[:k + 1])) for k in range(n + 1))
        lip_sup = max(
            sum((lR[k] - lP[k]) * sum(s[:k]) for k in range(n + 1))
            for s in product((-1, 1), repeat=n)
        )
        assert cdf_sum == lip_sup
    print("  [1] Exact regular/slice moments, 6-cycle involutions, and W1 duality OK")


def check_certificate_and_derivative():
    n = 5
    _, bits, stars, inside = graph_tools(n)
    K = len(bits)
    total = 0
    for cap in (2, 3, 5):
        solve = colour_solver(n, inside, cap)
        val = [solve(g) for g in range(1 << K)]
        for g, (t, W) in enumerate(val):
            assert not (g & W)
            assert all(pc(W & row) < cap for row in stars)
            absent = [b for b in bits.values() if not (g & b)]
            for i in absent:
                ti, Wi = val[g | i]
                assert ti in (t, t + 1) and (ti == t or (W & i))
                for j in absent:
                    if i == j:
                        continue
                    tj, Wj = val[g | j]
                    tb = val[g | i | j][0]
                    total += 1
                    if sorted([t, tb]) != sorted([ti, tj]):
                        assert ((W & i) and ((W | Wi) & j)) or ((W & j) and ((W | Wj) & i))
    assert total == 69120
    # Exact mask derivative identity at n=5, d=2, t=1/3, and general t
    regular = [g for g in range(1 << K) if all(pc(s & g) == 2 for s in stars)]
    assert len(regular) == 12
    lhs = rhs = 0
    vals = [k * k for k, _ in val]
    for r in regular:
        for x, fx in enumerate(vals):
            a = pc(r ^ x)
            lhs += fx * (
                (a * 5 ** (K - a) if a else 0)
                - ((K - a) * 5 ** (K - a - 1) if a < K else 0)
            )
            for b in bits.values():
                if x & b:
                    continue
                rest = a - bool(r & b)
                rhs += (1 if not (r & b) else -1) * (vals[x | b] - fx) * 5 ** (K - 1 - rest)
    assert lhs == rhs and F(lhs, 2 * 6 ** (K - 1) * len(regular)) == F(-70975, 78732)
    print(f"  [2] Certificate mixed differences ({total}) & exact mask derivative OK")


def check_six_pair_telescope_and_unmask():
    """Verify u - v in {1, 2, 3} across all 64 masks and all deletion-before-addition
    orders (522 steps), negative control for reversed order, and exact unmask identity."""
    base = (1, 0, 1, 0, 1, 0)
    steps = 0
    bad_min = 99
    for m in product((0, 1), repeat=6):
        dele = [i for i in range(1, 6) if base[i] and not m[i]]
        add = [i for i in range(1, 6) if not base[i] and not m[i]]
        for proper in (True, False):
            A, B = (dele, add) if proper else (add, dele)
            for o1 in permutations(A):
                for o2 in permutations(B):
                    cur = list(base)
                    for h in o1 + o2:
                        tgt = [0 if (i in (0, h) or m[i]) else cur[i] for i in range(6)]
                        gap = 3 - sum(tgt)
                        if proper:
                            assert 1 <= gap <= 3
                            steps += 1
                        else:
                            bad_min = min(bad_min, gap)
                        cur[h] ^= 1
                    assert all(cur[i] == (base[i] ^ (1 - m[i])) for i in range(1, 6))
    assert steps == 522 and bad_min == -1
    # Exact unmasking per-pair identity: Pr(Y=y)*(p/q)^(u-y) = Pr(R=u)
    for k in range(1, 95):
        p = F(k, 100)
        q = 1 - p
        for y in (0, 1):
            for u in (0, 1):
                lhs = (p if y else q) * (p / q) ** (u - y)
                assert lhs == (p if u else q)
    # Sequential pushforward density bound on n=6, d=2,3 for disjoint & incident S
    sp = Space(6)
    G_by_d = {d: set(sp.regular(d)) for d in (2, 3)}
    for d, G in G_by_d.items():
        for S in ((0, 14), (0, 1)):
            PA = {}
            for g in G:
                for e_idx in S:
                    u, v = sp.pairs[e_idx]
                    first = 1 - ((g >> e_idx) & 1)
                    out = []
                    for inner in permutations(set(range(6)) - {u, v}):
                        seq = (u,) + inner + (v,)
                        ok = True
                        tmask = 0
                        for step_i, (x, y) in enumerate(zip(seq, seq[1:])):
                            b = sp.e[x, y]
                            bi = b.bit_length() - 1
                            if bi in S or ((g >> bi) & 1) != (first ^ (step_i & 1)):
                                ok = False
                                break
                            tmask |= b
                        if ok:
                            out.append(tmask)
                    PA[g, e_idx] = out
            good = {g for g in G if all(PA[g, e_idx] for e_idx in S)}
            for u_pat in product((0, 1), repeat=len(S)):
                mu = {g: F(1) for g in good if all(((g >> e_idx) & 1) == b for e_idx, b in zip(S, u_pat))}
                bound = F(1)
                for e_idx in S:
                    if not mu:
                        break
                    if not any(PA[g, e_idx] for g in mu):
                        mu = {}
                        break
                    lo = min(len(PA[g, e_idx]) for g in mu if PA[g, e_idx])
                    nu = {}
                    for g, w in mu.items():
                        for tmask in PA[g, e_idx]:
                            nxt = g ^ tmask ^ (1 << e_idx)
                            nu[nxt] = nu.get(nxt, F(0)) + w / len(PA[g, e_idx])
                    hi = max((len(PA[g, e_idx]) for g in nu), default=0)
                    bound *= F(hi, lo)
                    mu = nu
                if mu:
                    assert max(mu.values()) <= bound
    print(f"  [3] Six-pair telescope ({steps} steps), unmask identity, sequential pushforward OK")


def _solve_exact_cover_lp_basic(n, ind_sets):
    """Exact rational simplex/vertex solver for min sum w_I s.t. sum_{I ni v} w_I = 1, w >= 0.
    For small n (n=4,5), finds a basic optimal solution with |support| <= n."""
    # Vertices of {w >= 0 : A w = 1} arise from choosing a nonsingular subset of <= n columns.
    # For n=4 (at most 15 independent sets), exact simplex with Bland's rule is instantaneous.
    m = n
    # Build columns as integer bitmasks (excluding empty set); singletons form initial basis.
    cols = [s for s in ind_sets if s != 0]
    ncols = len(cols)
    # Singletons are 1<<0, ..., 1<<(n-1)
    basis = [cols.index(1 << i) for i in range(n)]
    # Standard simplex tableau with rational Fractions: rows 0..m-1, rhs at col ncols
    # Initial basis is identity matrix, cost c_j = 1 for all j
    tab = []
    for i in range(m):
        row = [F((cols[j] >> i) & 1) for j in range(ncols)] + [F(1)]
        tab.append(row)
    # Reduced costs: c_j - c_B^T A_j = 1 - sum_i tab[i][j]
    rc = [F(1) - sum(tab[i][j] for i in range(m)) for j in range(ncols)] + [-F(m)]
    while True:
        # Entering column (Bland's rule: first negative reduced cost)
        enter = -1
        for j in range(ncols):
            if rc[j] < 0:
                enter = j
                break
        if enter == -1:
            break
        # Leaving row (min ratio test)
        leave = -1
        best_ratio = None
        for i in range(m):
            a = tab[i][enter]
            if a > 0:
                ratio = tab[i][ncols] / a
                if best_ratio is None or ratio < best_ratio or (
                    ratio == best_ratio and basis[i] < basis[leave]
                ):
                    best_ratio = ratio
                    leave = i
        assert leave != -1
        piv = tab[leave][enter]
        tab[leave] = [x / piv for x in tab[leave]]
        for i in range(m):
            if i != leave and tab[i][enter] != 0:
                fac = tab[i][enter]
                tab[i] = [tab[i][j] - fac * tab[leave][j] for j in range(ncols + 1)]
        fac = rc[enter]
        if fac != 0:
            rc = [rc[j] - fac * tab[leave][j] for j in range(ncols + 1)]
        basis[leave] = enter
    sol = {}
    for i in range(m):
        if tab[i][ncols] > 0:
            sol[cols[basis[i]]] = tab[i][ncols]
    opt = -rc[ncols]
    assert sum(sol.values()) == opt and len(sol) <= n
    for v in range(n):
        assert sum(w for s, w in sol.items() if (s >> v) & 1) == 1
    return opt, sol


def check_fractional_lp_certificate():
    """Verify the basic-solution LP certificate bounds for chi_f on all order-4 graphs
    and a deterministic sample of order-5 graphs (upgrade M2)."""
    for n, caps in ((4, (2, 3, 4)), (5, (2, 3))):
        pairs, bits, stars, inside = graph_tools(n)
        K = len(bits)
        graphs = list(range(1 << K)) if n == 4 else [
            (17 * idx + 5) & ((1 << K) - 1) for idx in range(40)
        ]
        checked_mixed = 0
        for cap in caps:
            memo = {}

            def get_lp(g):
                if g not in memo:
                    ind_sets = [
                        s for s in range(1, 1 << n)
                        if pc(s) <= cap and not (g & inside[s])
                    ]
                    memo[g] = _solve_exact_cover_lp_basic(n, ind_sets)
                return memo[g]

            for g in graphs:
                opt, sol = get_lp(g)
                assert len(sol) <= n
                u = {}
                for edge, b in bits.items():
                    if not (g & b):
                        u[b] = sum(w for s, w in sol.items() if (inside[s] & b))
                W = {b for b, val in u.items() if val > 0}
                assert len(W) <= n * comb(cap, 2)
                for v in range(n):
                    deg_u = sum(val for b, val in u.items() if (stars[v] & b))
                    assert deg_u <= cap - 1
                assert sum(u.values()) <= F(n * (cap - 1), 2)
                absent = list(u.keys())
                for e_b in absent:
                    opte, sole = get_lp(g | e_b)
                    assert 0 <= opte - opt <= u[e_b]
                    if e_b not in W:
                        assert opte == opt
                for e_b, h_b in combinations(absent, 2):
                    opte, sole = get_lp(g | e_b)
                    opth, _ = get_lp(g | h_b)
                    opteh, _ = get_lp(g | e_b | h_b)
                    assert 0 <= opteh - opt <= u[e_b] + u[h_b]
                    mixed = opteh - opte - opth + opt
                    if e_b not in W and h_b not in W:
                        assert mixed == 0
                    if e_b in W:
                        uh_e = sum(w for s, w in sole.items() if (inside[s] & h_b))
                        assert abs(mixed) <= u[h_b] + uh_e
                    checked_mixed += 1
    print(f"  [4] Basic-solution LP certificate for chi_f verified ({checked_mixed} pairs) OK")


def check_log_score_and_chord():
    n = 5
    _, bits, _, inside = graph_tools(n)
    labels = [v for v in range(1 << n) if pc(v) in (2, 3)]
    w = {v: 5 if pc(v) == 2 else 17 for v in labels}
    matches = [(0, 1)] + [(inside[v], w[v]) for v in labels]
    matches.extend(
        (inside[u] | inside[v], w[u] * w[v])
        for u, v in combinations(labels, 2) if not (u & v)
    )
    score = [sum(a for m, a in matches if not (m & g)) for g in range(1 << len(bits))]
    checked = splits = 0
    for g, z in enumerate(score):
        allowed = [(m, a) for m, a in matches if not (m & g)]
        free = [i for i in bits.values() if not (g & i)]
        for i, j in combinations(free, 2):
            u = sum(a for m, a in allowed if m & i)
            v = sum(a for m, a in allowed if m & j)
            both = sum(a for m, a in allowed if (m & i) and (m & j))
            assert score[g | i | j] == z - u - v + both
            mixed = log(z) + log(score[g | i | j]) - log(score[g | i]) - log(score[g | j])
            close(mixed, log(z * (z - u - v + both) / ((z - u) * (z - v))))
            if 4 * max(u, v) <= z:
                assert abs(mixed) <= 2 * (both / z + u * v / (z * z)) + 1e-12
            checked += 1
        for i in free:
            base = score[g | i]
            amounts = [
                w[v] * (1 + sum(w[u] for u in labels if not ((u & v) or (inside[u] & g))))
                for v in labels if (inside[v] & i) and not (inside[v] & g)
            ]
            assert base + sum(amounts) == z
            values = [base]
            for a in amounts:
                values += [val + a for val in values]
            gap = fsum(log(x) for x in values) / len(values) - (log(z) + log(base)) / 2
            bound = fsum(log1p(a / base) * log1p(b / base) for a, b in combinations(amounts, 2))
            assert -1e-12 <= gap <= bound + 1e-12
            diff = fsum(cos(log(x)) for x in values) / len(values) - (cos(log(z)) + cos(log(base))) / 2
            assert abs(diff) <= 2 * gap + 1e-12
            splits += 1
    assert checked == 11520 and splits == 5120
    # Deterministic seeded chord inequality test over 3,000 cases
    rnd = random.Random(20261229)
    max_ratio = 0.0
    for _ in range(3000):
        k = rnd.randrange(2, 6)
        r = [exp(rnd.uniform(-6, 6)) for _ in range(k)]
        s = rnd.random()
        a0 = rnd.uniform(-2, 2)
        freq = rnd.uniform(0.05, 4.0)
        pv0 = pv1 = 0.0
        for x in product((0, 1), repeat=k):
            pr = 1.0
            for b in x:
                pr *= s if b else (1.0 - s)
            zv = log1p(sum(b * c for b, c in zip(x, r)))
            pv0 += pr * zv
            pv1 += pr * sin(freq * zv + a0)
        zfull = log1p(sum(r))
        gain = pv0 - s * zfull
        diff = abs(pv1 - (1.0 - s) * sin(a0) - s * sin(freq * zfull + a0))
        assert gain > -1e-12
        max_ratio = max(max_ratio, diff / ((freq + freq * freq) * gain + 1e-15))
    assert max_ratio <= 1.0 + 1e-6
    print(f"  [5] Log-score mixed diffs ({checked}), pivot splits ({splits}), chord max={max_ratio:.3f} OK")


def check_phase_wrap_and_mckay():
    A = 2 / log(2)

    def B_prob(m):
        def stats(z):
            wt = [exp(z * j - j * j / A) for j in range(80)]
            return fsum(j * u for j, u in enumerate(wt)) / fsum(wt), 1 / fsum(wt)

        return stats(bisect_increasing(lambda z: stats(z)[0], -5, 6, m))[1]

    def J_fn(y):
        return A * (y + (1 - y) * log1p(-y)) / y

    xc = bisect_increasing(lambda x: x - J_fn(B_prob(A - x)), 0, 0.5)
    close(xc, 0.02905439186640362, 2e-14)
    threshold = 2 * log(A) - 1
    close(A * A * exp(-threshold), e)
    for d0 in (0, 0.001, 0.1, 1, 2, e):
        w = bisect_increasing(lambda y: y - exp(-d0 * y), 0, 1)
        v = w - d0 * w * w / 2
        assert (d0 == 0 and v == 1) or (d0 > 0 and v > w * w)
        if d0 == e:
            close(d0 * w, 1)
    for i in range(1001):
        x = i / 1000
        beta = max(x, 1 - x) / 2
        assert beta >= 0.25 and beta >= x / 2
        if x <= xc:
            assert (1 - x) / 2 == beta
        for j in range(101):
            h = j / 200
            width = max(min(x, 2 - 2 * h - x), 1 - 2 * h - x) / 2
            assert width >= (1 - 2 * h) / 4 - 1e-14
    close(140 / 16 - 15 / 4, 5)
    assert 141 / 16 - 15 / 4 > 5 and 139 / 16 - 15 / 4 < 5

    # High-precision wrap-layer variance comparison at r = 20, 40, 80
    with localcontext() as ctx:
        ctx.prec = 100
        one = Decimal(1)
        results = []
        for r in (20, 40, 80):
            lo, hi = r, 2 * r
            while comb(hi, r) * r * r < (hi << comb(r, 2)):
                hi *= 2
            while lo + 1 < hi:
                mid = (lo + hi) // 2
                if comb(mid, r) * r * r >= (mid << comb(r, 2)):
                    hi = mid
                else:
                    lo = mid
            n = hi + (1 - hi) % 4
            s = r - 1
            K = comb(s, 2)
            N = comb(n, 2)
            a = [one]
            for j in range(2 * K):
                a.append(a[-1] * (N // 2 - j) / (N - j))
            S = comb(n, s)
            mu = Decimal(S) / (1 << K)
            prod_q = one / (1 << K)
            vp = vs = Decimal(0)
            for i in range(s + 1):
                cnt = comb(s, i) * comb(n - s, s - i)
                m_cnt = 2 * K - comb(i, 2)
                vp += cnt * (one / (1 << m_cnt) - prod_q * prod_q)
                vs += cnt * (a[m_cnt] - a[K] * a[K])
            vp, vs = vp * S / mu, vs * S / mu
            term = mu * K * K / N
            assert vp > vs > 0
            results.append((float(vp - 1 - term), float(vs - 1)))
        for idx in (0, 1):
            assert abs(results[-1][idx]) < abs(results[0][idx]) and abs(results[-1][idx]) < 1e-3

    # McKay dense first-moment algebra & exact transfer DP on disjoint cliques
    for n, t, degs in [
        (100, F(1, 2), [9] * 100),
        (120, F(3, 7), [4] * 60 + [9] * 60),
        (150, F(1, 3), [9] * 60 + [0] * 90),
    ]:
        m = F(sum(degs), 2)
        mean, var = moments(degs)
        R_val = t / (1 - t) * (m / n - F(sum(x * x for x in degs), 2 * n) + m * m / (n * n))
        M_val = -t / (1 - t) * m * m / (n * n)
        assert R_val - M_val == t / (2 * (1 - t)) * (mean - var)

    def count_avoid(n, d, s):
        @lru_cache(None)
        def go(st):
            if not st:
                return 1
            b = st[0]
            need = b[0]
            fixed = [b[1:]] if len(b) > 1 else []
            others = st[1:]
            cur = {((), 0): 1}
            for bl in others:
                opts = {}
                for x in product((0, 1), repeat=len(bl)):
                    if any(y and not z for y, z in zip(x, bl)):
                        continue
                    key = (tuple(sorted((z - y for y, z in zip(x, bl)), reverse=True)), sum(x))
                    opts[key] = opts.get(key, 0) + 1
                nx = {}
                for (bs, u_cnt), wt in cur.items():
                    for (nb_, k_cnt), c_cnt in opts.items():
                        if u_cnt + k_cnt <= need:
                            K_st = (tuple(sorted(bs + (nb_,), reverse=True)), u_cnt + k_cnt)
                            nx[K_st] = nx.get(K_st, 0) + wt * c_cnt
                cur = nx
            return sum(
                wt * go(tuple(sorted(list(bs) + fixed, key=lambda z: (len(z), z))))
                for (bs, u_cnt), wt in cur.items() if u_cnt == need
            )

        return go(tuple([(d,) * s] * (n // s)))

    assert count_avoid(6, 3, 1) == 70 and count_avoid(8, 3, 1) == 19355
    for s, n, d in ((2, 10, 4), (3, 9, 4)):
        J_e = (n // s) * comb(s, 2)
        N0 = comb(n, 2)
        M_e = n * d // 2
        r_ratio = count_avoid(n, d, s) / count_avoid(n, d, 1)
        m_ratio = comb(N0 - J_e, M_e) / comb(N0, M_e)
        assert log(r_ratio / m_ratio) > 0
    print(f"  [6] Phase x_c={xc:.9f}, 100-digit wrap table, and McKay exact DP OK")


# ---------------------------------------------------------------------------
# Part II: Direct regular-space saturated & jammed CLTs, protected switching,
#          and sublinear quantitative sandwich
# ---------------------------------------------------------------------------

def check_paths_transfers_and_rounding():
    sp = Space(6)
    uv = sp.e[0, 1]
    table = [sp.degrees(g) for g in range(sp.every + 1)]
    paths = []
    for inner in permutations(range(2, 6)):
        seq = (0,) + inner + (1,)
        edges = [sp.e[p] for p in zip(seq, seq[1:])]
        paths.append((sum(edges[::2]), sum(edges[1::2])))
    cycles = count = 0
    for g, deg in enumerate(table):
        for odd, even in paths:
            on = g & (odd | even)
            if on not in (odd, even):
                continue
            f = g ^ odd ^ even
            shift = 1 if on == even else -1
            assert table[f] == (deg[0] + shift, deg[1] + shift) + deg[2:]
            count += 1
            if bool(g & uv) == (on == even):
                assert table[f ^ uv] == deg
                cycles += 1
    assert count == 49152 and cycles == 24576
    counts = defaultdict(lambda: [0, 0])
    for g in sp.regular(2):
        for h in subsets(g & ~uv):
            for odd, even in paths:
                if h & (odd | even):
                    continue
                if (g & (odd | even | uv)) in (odd, even | uv):
                    counts[h][int(bool(g & uv))] += 1
    assert len(counts) == 63 and all(a == b and a > 0 for a, b in counts.values())

    # Degree-transfer exact density identity on order 6
    moves = Counter()
    predicted = Counter()
    for g in range(sp.every + 1):
        deg = sp.degrees(g)
        if deg[0] == 5 or deg[1] == 0:
            continue
        choices = [w for w in range(2, 6) if (g & sp.e[1, w]) and not (g & sp.e[0, w])]
        for w in choices:
            moves[g ^ sp.e[0, w] ^ sp.e[1, w]] += F(1, len(choices))
    for f in range(sp.every + 1):
        u_deg, v_deg, *_ = sp.degrees(f)
        if u_deg == 0 or v_deg == 5:
            continue
        z = int(bool(f & sp.e[0, 1])) + sum(
            bool(f & sp.e[0, w]) and bool(f & sp.e[1, w]) for w in range(2, 6)
        )
        predicted[f] = F(u_deg - z, v_deg + 1 - z)
    assert len(predicted) == 30720 and len(moves) == 22400
    assert all(moves[f] == predicted[f] for f in set(moves) | set(predicted))

    # Exact bounded-gap rounding steps
    cases = 0
    for p in (F(1, 2), F(7, 9), F(19, 31), F(17, 80), F(13, 17)):
        delta = F(1, 25)

        def next_order(n_val):
            n_val += n_val % 2
            while (p * n_val) % 2 >= delta / 4:
                n_val += 2
            assert int(p * n_val) == 2 * int(p * n_val / 2)
            return n_val

        n_cur = next_order(10000)
        for a in range(11, 59):
            for r in (15, 60, 233):
                target = n_cur + a * r
                nxt = next_order(target)
                assert 0 <= nxt - target <= 2 * p.denominator
                assert abs(int(p * nxt) - int(p * n_cur) - p * (nxt - n_cur)) < delta / 4
                n_cur = nxt
                cases += 1
    assert cases == 720
    print(f"  [7] 5-paths ({count}), degree transfers ({len(predicted)}), rounding ({cases}) OK")


def check_protected_switches_and_marks():
    sp = Space(6)
    e_map = sp.e
    mask = sum(e_map[p] for p in ((0, 2), (0, 3), (1, 4), (1, 5), (2, 4), (2, 5), (3, 4), (3, 5)))
    tests = (e_map[2, 3], e_map[4, 5])
    tops = [pairs for _, pairs in sp.labels[3]]
    pivot = e_map[0, 1]

    @lru_cache(None)
    def history(g, red):
        blue = g ^ red
        top = tuple((t, t & g) for t in tops if not (t & blue))
        successful = tuple(t for t in tests if not (g & t))
        frozen = sum(successful)
        for t, _ in top:
            frozen |= t
        return (top, successful), frozen

    paths = []
    for i, j in permutations(range(2, 6), 2):
        m, c = e_map[0, i] | e_map[1, j], e_map[i, j]
        if ((m | c) & ~mask) == 0:
            paths.append((m, c))
    forward, backward = Counter(), Counter()
    blocked = good = recolours = states = 0
    for g in sp.regular(4):
        for red in subsets(g):
            states += 1
            hist, frozen = history(g, red)
            if pivot & frozen:
                continue
            weight = 2 ** pc(g ^ red)
            if red & pivot:
                assert history(g, red ^ pivot)[0] == hist
                recolours += 1
                continue
            for side, centre in paths:
                if frozen & (side | centre):
                    continue
                is_forward = bool(g & pivot)
                if is_forward:
                    if (side & g) or not (red & centre):
                        continue
                elif (side & red) != side or (g & centre):
                    continue
                f, new_red = g ^ side ^ centre ^ pivot, red ^ side ^ centre
                assert sp.degrees(f) == (4,) * 6 and (new_red & ~f) == 0
                hist2 = history(f, new_red)[0]
                if is_forward:
                    created = any((t & pivot) and not (t & (f ^ new_red)) for t in tops)
                    assert (hist2 != hist) == created
                    if created:
                        blocked += 1
                        continue
                    forward[hist] += weight
                    good += 1
                else:
                    assert hist2 == hist
                    backward[hist] += weight
    assert states == 61440 and good == 196 and blocked == 60 and len(forward) == 25
    assert all(forward[k] == 2 * backward[k] for k in set(forward) | set(backward))
    for p in (F(1, 9), F(2, 5), F(9, 10)):
        for rho in (F(1, 3), F(1, 19)):
            q = 1 - p
            assert (q * q * p * rho) * rho / ((1 - rho) * q * (p * rho) ** 2) == q / (p * (1 - rho))

    # Marked restoration with 3-regular states on 6 vertices
    side, centre = e_map[0, 2] | e_map[1, 3], e_map[2, 3]
    test = pivot | e_map[0, 4] | e_map[1, 4]
    tops4 = [pairs for _, pairs in sp.labels[4]]
    fail = Counter()
    fwd, rev = Counter(), Counter()
    for g in sp.regular(3):
        for red in subsets(g):
            if g & pivot:
                if (red & pivot) or not (red & centre) or (g & side):
                    continue
            elif (g & centre) or (red & side) != side:
                continue
            hist = tuple((t, t & g) for t in tops4 if not (t & (g ^ red)))
            if any(t & (side | centre | pivot) for t, _ in hist):
                continue
            other = g ^ side ^ centre ^ pivot
            red2 = red ^ side ^ centre
            hist2 = tuple((t, t & other) for t in tops4 if not (t & (other ^ red2)))
            for mark, wt in ((False, 3), (True, 2)):
                if mark and not (g & test):
                    continue
                w = wt * (2 ** pc(g ^ red))
                bad_top = hist2 != hist
                bad_test = mark and not (other & test)
                if not (g & pivot):
                    assert not bad_top and not bad_test
                    rev[hist] += w
                    continue
                assert bad_top == any((t & pivot) and not (t & (other ^ red2)) for t in tops4)
                assert bad_test == (mark and (g & test) == pivot)
                fail[bad_top, bad_test] += 1
                if not bad_top and not bad_test:
                    fwd[hist] += w
    assert len(fwd) > 0 and all(fwd[h] == 2 * rev[h] for h in set(fwd) | set(rev))
    assert fail[False, False] == 653 and fail[True, False] == 455
    assert fail[False, True] == 39 and fail[True, True] == 13
    print(f"  [8] Protected switches ({states} states, {len(forward)} fibres) & marked restoration OK")


def check_packings_menus_and_components():
    sp = Space(6)
    allv = (1 << sp.n) - 1
    checked = [0, 0]
    obstructions = [0, 0]
    for g in range(sp.every + 1):
        present = [v for layer in sp.labels for v, edges in layer if not (g & edges)]
        if max(pc(v) for v in present) > 4:
            continue

        @lru_cache(None)
        def chi(v):
            if not v:
                return 0
            return 1 + min(chi(v ^ u) for u in present if (u & (-v & v)) and not (u & ~v))

        for idx, ell in enumerate((3, 2)):
            classes = [v for v in present if pc(v) > ell]

            @lru_cache(None)
            def winner(v):
                return max(
                    [(0, v)] + [
                        (pc(u) - ell + t, rem)
                        for u in classes if not (u & ~v)
                        for t, rem in [winner(v ^ u)]
                    ]
                )

            best, rem = winner(allv)
            bound = (sp.n - best + ell - 1) // ell
            assert chi(allv) >= bound
            if chi(rem) <= (pc(rem) + ell - 1) // ell:
                assert chi(allv) == bound
                checked[idx] += 1
            elif chi(allv) > bound:
                obstructions[idx] += 1
    assert checked == [4630, 23597] and obstructions == [27591, 7379]

    # Mixed menu derivative & pivotal counting on order 5
    sp5 = Space(5)
    labels = sp5.labels[2]
    size = len(labels)
    pi = F(1, 2)
    present_masks = [sp5.every ^ g for g in sp5.regular(2)]

    @lru_cache(None)
    def value(mask):
        if not mask:
            return 0
        j = (mask & -mask).bit_length() - 1
        v = labels[j][0]
        disjoint = sum(1 << i for i, (u, _) in enumerate(labels) if not (v & u))
        return max(value(mask ^ (1 << j)), 1 + value(mask & disjoint))

    for x in range(1 << size):
        assert sum(value(x) > value(x & ~(1 << j)) for j in range(size)) <= value(x)
        for j in range(size):
            for i in range(j):
                if labels[i][0] & labels[j][0]:
                    base = x & ~((1 << j) | (1 << i))
                    assert (
                        value(base | (1 << i) | (1 << j)) - value(base | (1 << i))
                        <= value(base | (1 << j)) - value(base)
                    )

    def stat(x):
        return (value(x) + pc(x)) ** 2

    for u_val in (F(1, 3), F(3, 5)):
        derivative = discrete = F(0)
        for y in present_masks[:2]:
            agree, differ = (1 + u_val) / 2, (1 - u_val) / 2
            for x in range(1 << size):
                a = pc(x ^ y)
                prob = agree ** (size - a) * differ ** a
                derivative += prob * stat(x) * ((size - a) / (1 + u_val) - a / (1 - u_val))
                for j in range(size):
                    bit = 1 << j
                    if not (x & bit):
                        py = int(bool(y & bit))
                        discrete += (
                            prob / (1 - (u_val * py + (1 - u_val) * pi))
                            * (py - pi) * (stat(x | bit) - stat(x))
                        )
        assert derivative == discrete

    # Exact Mobius component inversion on order 5
    disjoint_cases = 0
    for lbls in (sp5.labels[3], sp5.labels[2]):
        nlabels = len(lbls)
        total = 1 << nlabels
        reach = [sum(1 << i for i, (u, _) in enumerate(lbls) if v & u) for v, _ in lbls]
        val = [0] * total
        conn = [False] * total
        for mask in range(1, total):
            j = (mask & -mask).bit_length() - 1
            val[mask] = max(val[mask ^ (1 << j)], 1 + val[mask & ~reach[j]])
            visited, todo = 0, 1 << j
            while todo:
                bit = todo & -todo
                visited |= bit
                todo = (todo | reach[bit.bit_length() - 1]) & mask & ~visited
            conn[mask] = visited == mask
        defic = [pc(m) - val[m] for m in range(total)]
        coeff = defic.copy()
        for j in range(nlabels):
            for m in range(total):
                if m & (1 << j):
                    coeff[m] -= coeff[m ^ (1 << j)]
        for mask in range(total):
            if mask and not conn[mask]:
                disjoint_cases += 1
                assert coeff[mask] == 0
            assert sum(coeff[m] for m in subsets(mask)) == defic[mask]
            for k in (1, 2, 3, 4):
                z_cnt = sum(conn[m] and pc(m) == k + 1 for m in subsets(mask))
                approx = sum(coeff[m] for m in subsets(mask) if pc(m) <= k)
                assert abs(defic[mask] - approx) <= (k + 1 + (2 ** (k + 1)) * k * (2 ** k)) * z_cnt
    assert disjoint_cases == 55
    print(f"  [9] Ceiling implications {checked}, mixed menus, & Mobius inversion OK")


def check_moments_fragments_and_exponents():
    sp = Space(6)
    partitions = [
        e_m | (sp.every & sum(sp.e[p] for p in combinations([i for i in range(6) if not ((v >> i) & 1)], 2)))
        for v, e_m in sp.labels[3]
    ]
    total = total2 = 0
    for g in range(sp.every + 1):
        val = sum(not (g & p) for p in partitions)
        total += val
        total2 += val * val
    ratio = F(total2 * (sp.every + 1), total * total)
    assert ratio == 10 and ratio == F(
        sum(2 ** pc(x & y) for x in partitions for y in partitions),
        len(partitions) ** 2,
    )
    # Restricted perfect matchings on 12 vertices
    n, ell = 12, 3
    forbid = {frozenset((i, i + 1)) for i in range(0, n, 2)}
    freq = Counter()

    def search(rem, blocks):
        if not rem:
            for i in range(len(blocks) + 1):
                for fam in combinations(blocks, i):
                    freq[fam] += 1
            return
        for others in combinations(rem[1:], ell - 1):
            b = (rem[0],) + others
            if not any(f.issubset(b) for f in forbid):
                search(tuple(i for i in rem if i not in b), blocks + (b,))

    search(tuple(range(n)), ())
    tau = 2 * (n // ell) * factorial(ell) * (exp(1) / n) ** ell
    assert freq[()] == 4960 and all(c / freq[()] <= tau ** len(h) for h, c in freq.items())
    assert sum((sqrt(2) / 8) ** j for j in range(1, 100)) < 0.25

    # Exact posterior fragment identity
    menu = [0b11100, 0b10011, 0b01110, 0b00111]
    p_f = F(2, 5)
    likelihood = bound = failure = F(0)
    for z in range(32):
        mass = p_f ** pc(z) * (1 - p_f) ** (5 - pc(z))
        weights = {s: p_f ** (-pc(s)) / len(menu) for s in menu if (s & z) == s}
        likelihood += mass * sum(weights.values())
        bound += mass * sum(
            v * w for s, v in weights.items() for t, w in weights.items() if pc(s & t) >= 2
        )
        for s in menu:
            if all(pc(t & ~z) >= 2 for t in menu if not (t & ~(z | s))):
                failure += mass / len(menu)
    pair = sum(p_f ** (-pc(s & t)) for s in menu for t in menu if pc(s & t) >= 2) / len(menu) ** 2
    assert likelihood == 1 and pair == bound and failure * failure <= bound

    # Alternating odds & balanced cell inequalities
    for r in (2, 7, 41, 103, 20000):
        for k in (3, 9, 38, 200, 27000, 10 ** 9):
            for a_e in (F(1, 100), -F(7, 100)):
                for b_e in (F(1, 12), -F(1, 200)):
                    p_v = k * (1 + b_e) / (r * (1 + a_e) + k * (1 + b_e))
                    rel = p_v / F(k, r + k) - 1
                    assert rel == r * (b_e - a_e) / (r * (1 + a_e) + k * (1 + b_e))
                    assert abs(rel) <= 3 * max(abs(a_e), abs(b_e)) * F(r, r + k)
    for h in (8, 15, 50, 100):
        for k in (10, 100, 10000):
            n_v = k * h
            delta = 0.1
            lam = 2 * (log(k) - delta) / h
            for s in range(2, h + 1):
                u = h - s
                logB = log(comb(h, s)) + log(factorial(h) // factorial(u)) + s * (1 - log(n_v)) + lam * comb(s, 2)
                if s <= h / 2:
                    assert logB <= s * (2 + log(h / s) + (-1 + s / h) * log(k)) + 1e-8
                else:
                    extra = 2 * u * (1 + log(h / u)) if u else 0
                    assert logB <= -delta * s * s / h - s * u / h * log(k) + extra + 2 * log(h) + 2
                    assert extra - u / 2 * log(k) <= 2 * h * k ** (-0.25) + 1e-8

    # Strict exponent margins across 1,386 phase choices and polynomial degrees
    min_margin = {}

    def positive(**vals):
        for name, gap in vals.items():
            assert gap > 0, (name, gap)
            min_margin[name] = min(gap, min_margin.get(name, gap))

    def completion(A, x, y, z):
        Y = max(x, y)
        eps = min((1 - Y) / 200, (1 - 2 * z) / 16)
        d = eps / 2
        while A * (-d * log(d) - (1 - d) * log1p(-d)) >= eps / 2:
            d /= 2
        h = ceil(101 / (1 - Y))
        r = ceil(5 / eps)
        positive(
            filler=y - A, distance=1 - 2 * z - 4 * eps, reserve=1 - Y - 2 * eps,
            degree=r * eps - 1, top_three=1 - 2 * z, top_triple=1 - z,
            outside=h * (1 - Y) - 2 - Y - 2 * eps, rainbow=h * h * (1 - Y) - 2 * h,
            skip1=12 - 2 * (1 + y), skip2=h * (1 - y) - 1 - y, skip3=h * (1 - y) - 2 - y,
            nopeel=1 - Y - eps - 4 * d, order=eps / 2 + A * (d * log(d) + (1 - d) * log1p(-d)),
            weighted=1 - Y - eps - 2 * d, dom0=0.98, dom1=1.98 - Y - eps, dom2=3.96 - (1 + Y + eps),
        )

    phase_cnt = 0
    for i in range(1, 100):
        A = i / 100
        lo, hi = 0.0, A
        for _ in range(150):
            m = (lo + hi) / 2
            if 1 - m + A * log(m) > 0:
                hi = m
            else:
                lo = m
        xmax = A - (lo + hi) / 2
        positive(interior=xmax, jamcap=0.3 - xmax)
        for frac in (0.005, 0.1, 0.35, 0.5, 0.8, 0.95, 0.999):
            x = xmax * frac
            lo, hi = 0.0, 1.0
            for _ in range(90):
                t = (lo + hi) / 2
                if A * (t + (1 - t) * log1p(-t)) / t < x:
                    lo = t
                else:
                    hi = t
            K_val = -A * log1p(-t)
            gamma = K_val - x
            scale = (1 - x) / 2
            positive(
                gamma=gamma - x, slack=1 - A - gamma, mass=1 - 2 * x,
                count=(1 + x) / 2 - 2 * x, pivot=scale - x,
                pivot_rest=scale - (3 * x - 1), triples=scale - (2 * x - 1),
                pair_first=1 - x, slope=gamma, centre=scale,
            )
            completion(A, x, (A + 1 - gamma) / 2, x)
            x = A + (1 - A) * frac
            positive(sat=1 - x, sat_pair=2 - 2 * x, sat_round=x / 2)
            completion(A, x, (A + x) / 2, 0.0)
            phase_cnt += 2
    for i in range(1, 100):
        x = F(i, 100)
        positive(plant=1 - x, residual=F(1, 4) - x / 4, transport=(1 - x) / 2, gain=x / 4, ratio=x / 2)
        trunc = int(x / (1 - x)) + 1
        positive(
            trunc=trunc * (1 - x) - x, variance1=x - (2 * x - 1),
            variance2=x - (4 * x - 3), variance3=x - (x - 1),
            near=1 - x, deficit_gap=(2 * x - 1) - (3 * x - 2),
        )
        xi = float(x)
        a0 = ceil(200 / xi)
        positive(
            quarter=1 - 0.75 - 0.15, matrix=0.75 - 0.60 - xi / 9, loss=0.25 * xi,
            reserve_cut=2 - 1.75, quadratic=2 * 0.6 - 1, cutoff=xi / 2 - xi / 3,
            trace=xi / 6 - xi / 9, contraction=xi / 9 - xi / 10, norm=0.15 - xi / 9,
            walk=((a0 // 2) // 2) * xi / 10 - 3, colour=xi / 2 - xi / 3,
            second=1 - 0.2 * xi, concentration=xi / 2,
        )
    assert phase_cnt == 1386 and len(min_margin) == 56
    print(f"  [10] Balanced moments, fragment posterior, & {len(min_margin)} strict margins ({phase_cnt} phases) OK")


def main():
    if not __debug__:
        raise SystemExit("Run without -O so assertions are enforced.")
    t0 = time.time()
    print("Running chromatic-number-random-regular-graphs finite verification suite...")
    check_exact_moments_and_switches()
    check_certificate_and_derivative()
    check_six_pair_telescope_and_unmask()
    check_fractional_lp_certificate()
    check_log_score_and_chord()
    check_phase_wrap_and_mckay()
    check_paths_transfers_and_rounding()
    check_protected_switches_and_marks()
    check_packings_menus_and_components()
    check_moments_fragments_and_exponents()
    print(f"PASS (all 10 finite verification blocks passed in {time.time() - t0:.2f}s)")


if __name__ == "__main__":
    main()
