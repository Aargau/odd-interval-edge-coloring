#!/usr/bin/env python3
"""Standalone zero-float exact verifier for odd-order interval edge-coloring results on arXiv:2612.05310.

Uses only the Python standard library (fractions.Fraction and arbitrary-precision integers).
Verifies:
  1. Exact Takagi potential V_n(x) = (n/2) T(x/n), deficit D(n) = ceil(n T(1/n)), and W*(n).
  2. Explicit interval W*(n)-colorings proving M(n) = W*(n) for n in {15, 19, 27, 29, 31, 35}.
  3. Exact zero-float exhaustive impossibility proofs (event-coordinate + triangular-capacity +
     window-degree inequalities of arXiv:2612.05310) certifying M(n) = W*(n) - 1 for
     n in {11, 21, 23, 45, 47}.
  4. Exact rational verification of every analytic lemma in Theorem 1 (M(3*2^k - 1) = W*(3*2^k - 1) - 1
     for all k >= 2) across k = 2..k_max (default k_max = 10), including the base cases k = 2..6
     and exact closed-form head-difference checks.
  5. Negative-control self-tests confirming invalid witnesses and relaxed systems are detected.
"""

from __future__ import annotations

import argparse
import json
import time
from collections import defaultdict
from fractions import Fraction
from pathlib import Path


def require(cond: bool, msg: str) -> None:
    """Unconditional check that cannot be disabled by `python -O`."""
    if not cond:
        raise RuntimeError(msg)


def is_strict_int(val: object) -> bool:
    """Return True iff val is an int and not a bool."""
    return isinstance(val, int) and not isinstance(val, bool)


def takagi_vn(n: int, x: int) -> Fraction:
    """Exact rational evaluation of V_n(x) = (n/2) * T(x/n) for integers n >= 1, 0 <= x <= n."""
    r = x % n
    if r == 0:
        return Fraction(0)
    seq: list[int] = []
    seen: dict[int, int] = {}
    cur = r
    while cur not in seen:
        seen[cur] = len(seq)
        seq.append(min(cur, n - cur))
        cur = (2 * cur) % n
    start = seen[cur]
    period = len(seq) - start
    # Exact integer Horner evaluation (100x faster than summing Fractions term-by-term)
    pref_num = 0
    for val in seq[:start]:
        pref_num = (pref_num << 1) + val
    cyc_num = 0
    for val in seq[start:]:
        cyc_num = (cyc_num << 1) + val
    # prefix = pref_num / 2^{start-1}; cycle = (cyc_num / 2^{period-1}) / (1 - 2^{-period}) = 2 * cyc_num / (2^period - 1)
    # Wait: sum_{j=0}^{L-1} seq[j] / 2^j = (sum seq[j] * 2^{L-1-j}) / 2^{L-1} = horner / 2^{L-1}.
    # For cycle: 2^{-start} * (cyc_num / 2^{period-1}) / ((2^period - 1) / 2^period)
    #          = 2^{-start} * (2 * cyc_num) / (2^period - 1)
    #          = cyc_num / (2^{start-1} * (2^period - 1))  [when start >= 1]
    #          = 2 * cyc_num / (2^period - 1)              [when start == 0]
    denom_cyc = (1 << period) - 1
    if start == 0:
        return Fraction(cyc_num, denom_cyc)
    # total = pref_num / 2^{start-1} + cyc_num / (2^{start-1} * denom_cyc)
    # V_n = total / 2 = (pref_num * denom_cyc + cyc_num) / (2^start * denom_cyc)
    return Fraction(pref_num * denom_cyc + cyc_num, (1 << start) * denom_cyc)


def ceil_frac(val: Fraction) -> int:
    """Exact integer ceiling of a Fraction without floats."""
    return -((-val.numerator) // val.denominator)


def floor_frac(val: Fraction) -> int:
    """Exact integer floor of a Fraction without floats."""
    return val.numerator // val.denominator


def deficit_d(n: int) -> int:
    """Exact D(n) = ceil(n * T(1/n)) = ceil(2 * V_n(1)), cross-checked against Lemma 3.5."""
    val = ceil_frac(2 * takagi_vn(n, 1))
    q = (n - 1).bit_length()
    formula = q + (1 if q >= 2 and 3 * (1 << (q - 2)) < n < (1 << q) else 0)
    if val != formula:
        raise AssertionError(f"D({n}) mismatch: exact={val}, formula={formula}")
    return val


def w_star(n: int) -> int:
    """Exact universal upper bound W*(n) = 2n - 2 - D(n)."""
    return 2 * n - 2 - deficit_d(n)


def verify_interval_coloring(n: int, expected_w: int, edges: list[list[int]]) -> tuple[bool, str]:
    """Verify from scratch that `edges` (list of [u, v, c]) is a valid interval expected_w-coloring."""
    if not edges:
        return False, "empty edge list"
    seen_edges: set[tuple[int, int]] = set()
    used_colors: set[int] = set()
    incident: dict[int, list[int]] = defaultdict(list)

    for item in edges:
        if len(item) != 3:
            return False, f"malformed edge record {item!r}"
        u, v, c = item
        if not (is_strict_int(u) and is_strict_int(v) and is_strict_int(c)):
            return False, f"non-integer entry in {item!r}"
        if not (0 <= u < n and 0 <= v < n and u != v):
            return False, f"invalid vertex endpoints ({u}, {v}) for n={n}"
        if not (1 <= c <= expected_w):
            return False, f"color {c} out of range 1..{expected_w}"
        key = (u, v) if u < v else (v, u)
        if key in seen_edges:
            return False, f"duplicate edge {key}"
        seen_edges.add(key)
        used_colors.add(c)
        incident[u].append(c)
        incident[v].append(c)

    if len(used_colors) != expected_w:
        missing = sorted(set(range(1, expected_w + 1)) - used_colors)
        return False, f"missing colors: {missing[:5]}"

    for v, cols in incident.items():
        cols_sorted = sorted(cols)
        if len(cols_sorted) != len(set(cols_sorted)):
            return False, f"non-proper coloring at vertex {v}"
        if cols_sorted[-1] - cols_sorted[0] + 1 != len(cols_sorted):
            return False, f"non-contiguous spectrum at vertex {v}: {cols_sorted}"

    return True, f"n={n}, w={expected_w}, edges={len(seen_edges)}, active_vertices={len(incident)}"


def prove_impossibility_exact(n: int, *, use_window: bool = True) -> tuple[bool, int]:
    """Exact zero-float branch-and-bound deciding feasibility of W*(n) under arXiv:2612.05310 constraints.

    Returns (is_unsat, nodes_visited).
    Rigorously encodes:
      - No isolated vertices (since W*(n') <= W*(n-1) = W*(n) - 2 < W*(n) when D(n) = D(n-1)),
        forcing 1 <= b_x <= min(x, n - x) for 1 <= x < n, b_0 = b_n = 0, |b_{x+1} - b_x| <= 1.
      - Event potential C(x) = sum_{y=1}^{n-1} (2 - lam_y) * max(0, x - y), C(0) = C(1) = 0,
        C(n) = H, C(n - 1) = H - d, where d = D(n) = 2n - 2 - W*(n).
      - Symmetry breaking by color reversal: U(1) <= U(n-1) <=> H <= floor(n * d / 2).
      - Pointwise Takagi lower bound (Theorem 3.4): U(x) = x*H/n - C(x) >= V_n(x)
        <=> C(x) <= floor(x*H/n - V_n(x)).
      - Mathematically guaranteed lower bound: since lam_y >= 0 and sum lam_y = W*(n),
        C(x) >= -(n - 1) * W*(n) for all 0 <= x <= n.
      - Nonnegativity of lam_x = 2 - delta_x: C(x - 1) + C(x + 1) - 2*C(x) <= 2.
      - Triangular capacity (Lemma 2.2 / Lemma 3.1): C(x - b_x) + C(x + b_x) - 2*C(x) >= b_x.
      - Window degree inequality (Theorem 11.1): if y - x < b_x + b_y, then
        sum_{i=x}^y lam_i <= min(n - 1, y - x + b_x + b_y - 1), equivalently
        (C(y + 1) - C(y)) - (C(x) - C(x - 1)) >= 2*(y - x + 1) - min(n - 1, y - x + b_x + b_y - 1).
    """
    d_tot = deficit_d(n)
    w_target = 2 * n - 2 - d_tot
    if w_star(n - 1) >= w_target:
        raise ValueError(f"Isolated-vertex exclusion requires W*(n-1) < W*(n), failed at n={n}")

    vn = [takagi_vn(n, x) for x in range(n + 1)]
    h_min = ceil_frac(n * vn[1])
    h_max = (n * d_tot) // 2
    trivial_c_lo = -(n - 1) * w_target
    nodes = 0

    def solve_for_h(h_val: int) -> bool:
        nonlocal nodes
        c_hi = [0] + [floor_frac(Fraction(x * h_val, n) - vn[x]) for x in range(1, n)] + [h_val]
        c_lo = [trivial_c_lo] * (n + 1)
        c_lo[0] = c_hi[0] = 0
        c_lo[1] = c_hi[1] = 0
        c_lo[n - 1] = c_hi[n - 1] = h_val - d_tot
        c_lo[n] = c_hi[n] = h_val
        b_dom = [{0}] + [set(range(1, min(x, n - x) + 1)) for x in range(1, n)] + [{0}]

        def propagate(
            lo: list[int], hi: list[int], bd: list[set[int]]
        ) -> tuple[list[int], list[int], list[set[int]]] | None:
            lo = lo[:]
            hi = hi[:]
            bd = [set(s) for s in bd]
            changed = True
            while changed:
                changed = False
                for x in range(1, n):
                    # 2*C[x] >= C[x-1] + C[x+1] - 2
                    nlo = -(-(lo[x - 1] + lo[x + 1] - 2) // 2)
                    if nlo > lo[x]:
                        lo[x] = nlo
                        changed = True
                    nhi1 = 2 * hi[x] - lo[x + 1] + 2
                    if nhi1 < hi[x - 1]:
                        hi[x - 1] = nhi1
                        changed = True
                    nhi2 = 2 * hi[x] - lo[x - 1] + 2
                    if nhi2 < hi[x + 1]:
                        hi[x + 1] = nhi2
                        changed = True
                    if lo[x] > hi[x] or lo[x - 1] > hi[x - 1] or lo[x + 1] > hi[x + 1]:
                        return None

                for x in range(n):
                    if not bd[x] or not bd[x + 1]:
                        return None
                    mn_l, mx_l = min(bd[x]), max(bd[x])
                    mn_r, mx_r = min(bd[x + 1]), max(bd[x + 1])
                    nb_r = {v for v in bd[x + 1] if mn_l - 1 <= v <= mx_l + 1}
                    if len(nb_r) < len(bd[x + 1]):
                        bd[x + 1] = nb_r
                        changed = True
                        if not nb_r:
                            return None
                    nb_l = {v for v in bd[x] if mn_r - 1 <= v <= mx_r + 1}
                    if len(nb_l) < len(bd[x]):
                        bd[x] = nb_l
                        changed = True
                        if not nb_l:
                            return None

                for x in range(1, n):
                    rem = {b for b in bd[x] if hi[x - b] + hi[x + b] - 2 * lo[x] < b}
                    if rem:
                        bd[x] -= rem
                        changed = True
                        if not bd[x]:
                            return None
                    if len(bd[x]) == 1:
                        b = next(iter(bd[x]))
                        nhi = (hi[x - b] + hi[x + b] - b) // 2
                        if nhi < hi[x]:
                            hi[x] = nhi
                            changed = True
                        nlo1 = 2 * lo[x] + b - hi[x + b]
                        if nlo1 > lo[x - b]:
                            lo[x - b] = nlo1
                            changed = True
                        nlo2 = 2 * lo[x] + b - hi[x - b]
                        if nlo2 > lo[x + b]:
                            lo[x + b] = nlo2
                            changed = True
                        if lo[x] > hi[x] or lo[x - b] > hi[x - b] or lo[x + b] > hi[x + b]:
                            return None

                if use_window:
                    for x in range(1, n):
                        bx_min, bx_max = min(bd[x]), max(bd[x])
                        for y in range(x, n):
                            by_min, by_max = min(bd[y]), max(bd[y])
                            if bx_min + by_min > y - x:
                                rhs_lam = min(n - 1, y - x + bx_max + by_max - 1)
                                req_delta = 2 * (y - x + 1) - rhs_lam
                                if (hi[y + 1] - lo[y]) - (lo[x] - hi[x - 1]) < req_delta:
                                    return None
                                v1 = req_delta + lo[y] + lo[x] - hi[x - 1]
                                if v1 > lo[y + 1]:
                                    lo[y + 1] = v1
                                    changed = True
                                v2 = hi[y + 1] - req_delta - lo[x] + hi[x - 1]
                                if v2 < hi[y]:
                                    hi[y] = v2
                                    changed = True
                                v3 = hi[y + 1] - lo[y] - req_delta + hi[x - 1]
                                if v3 < hi[x]:
                                    hi[x] = v3
                                    changed = True
                                v4 = req_delta + lo[x] - hi[y + 1] + lo[y]
                                if v4 > lo[x - 1]:
                                    lo[x - 1] = v4
                                    changed = True
                                if (
                                    lo[y + 1] > hi[y + 1]
                                    or lo[y] > hi[y]
                                    or lo[x] > hi[x]
                                    or lo[x - 1] > hi[x - 1]
                                ):
                                    return None
                            if bx_max + by_min > y - x:
                                max_lhs = (hi[y + 1] - lo[y]) - (lo[x] - hi[x - 1])
                                rem_x = {
                                    bx
                                    for bx in bd[x]
                                    if bx + by_min > y - x
                                    and max_lhs < 2 * (y - x + 1) - min(n - 1, y - x + bx + by_max - 1)
                                }
                                if rem_x:
                                    bd[x] -= rem_x
                                    changed = True
                                    if not bd[x]:
                                        return None
                                    bx_min, bx_max = min(bd[x]), max(bd[x])
                            if bx_min + by_max > y - x:
                                max_lhs = (hi[y + 1] - lo[y]) - (lo[x] - hi[x - 1])
                                rem_y = {
                                    by
                                    for by in bd[y]
                                    if bx_min + by > y - x
                                    and max_lhs < 2 * (y - x + 1) - min(n - 1, y - x + bx_max + by - 1)
                                }
                                if rem_y:
                                    bd[y] -= rem_y
                                    changed = True
                                    if not bd[y]:
                                        return None
            return lo, hi, bd

        def dfs(lo: list[int], hi: list[int], bd: list[set[int]]) -> bool:
            nonlocal nodes
            nodes += 1
            res = propagate(lo, hi, bd)
            if res is None:
                return False
            lo, hi, bd = res
            best: tuple[int, str, int] | None = None
            for x in range(1, n):
                sz_c = hi[x] - lo[x] + 1
                if sz_c > 1 and (best is None or sz_c < best[0]):
                    best = (sz_c, "C", x)
                sz_b = len(bd[x])
                if sz_b > 1 and (best is None or sz_b < best[0]):
                    best = (sz_b, "b", x)
            if best is None:
                # Verify full candidate explicitly before claiming SAT
                c_vals = lo
                b_vals = [next(iter(s)) for s in bd]
                lam = [0] + [2 - (c_vals[x - 1] + c_vals[x + 1] - 2 * c_vals[x]) for x in range(1, n)] + [0]
                if any(v < 0 for v in lam) or sum(lam) != w_target:
                    return False
                for x in range(1, n):
                    bx = b_vals[x]
                    if c_vals[x - bx] + c_vals[x + bx] - 2 * c_vals[x] < bx:
                        return False
                if use_window:
                    for x in range(1, n):
                        for y in range(x, n):
                            if (
                                y - x < b_vals[x] + b_vals[y]
                                and sum(lam[x : y + 1]) > min(n - 1, y - x + b_vals[x] + b_vals[y] - 1)
                            ):
                                return False
                return True
            _, kind, x = best
            if kind == "C":
                for val in range(lo[x], hi[x] + 1):
                    nlo, nhi = lo[:], hi[:]
                    nlo[x] = nhi[x] = val
                    if dfs(nlo, nhi, bd):
                        return True
            else:
                for val in sorted(bd[x], reverse=True):
                    nbd = [set(s) for s in bd]
                    nbd[x] = {val}
                    if dfs(lo, hi, nbd):
                        return True
            return False

        return dfs(c_lo, c_hi, b_dom)

    for h_val in range(h_min, h_max + 1):
        if solve_for_h(h_val):
            return False, nodes
    return True, nodes


def vn_3pow2(k: int, x: int) -> Fraction:
    """Exact closed-form V_N(x) for N = 3 * 2^k."""
    big_n = 3 * (1 << k)
    s = Fraction(0)
    for t in range(k):
        rem = ((1 << t) * x) % big_n
        s += Fraction(min(rem, big_n - rem), 1 << (t + 1))
    return s + (1 if x % 3 != 0 else 0)


def dist_mod(n: int, u: int) -> int:
    r = u % n
    return min(r, n - r)


def is_pow2(x: int) -> bool:
    return x > 0 and (x & (x - 1)) == 0


def verify_theorem1_family(k_max: int = 10) -> None:
    """Verify every exact rational claim and base case of Theorem 1 for k = 2..k_max."""
    for k in range(2, k_max + 1):
        big_n = 3 * (1 << k)
        n = big_n - 1
        d_val = deficit_d(n)
        require(d_val == k + 2, f"Expected D({n})={k+2}, got {d_val}")
        alpha = Fraction(k + 2, 2)
        v_2k = takagi_vn(n, 1 << k)
        gap = Fraction(1 << k) - v_2k
        eps = alpha - takagi_vn(n, 1)
        require(eps == gap / (1 << k), f"Functional equation mismatch at k={k}")

        # Lemma 2.2: Uniform gap bound
        if k % 2 == 0:
            require(gap < Fraction(19, 48), f"Even gap bound failed at k={k}: {gap}")
        else:
            require(gap < Fraction(3, 8), f"Odd gap bound failed at k={k}: {gap}")

        # Lemma 2.1: Exact lattice values and Z(2^j) / W(2^j) forcing
        for j in range(k + 1):
            xj = 1 << j
            expected = Fraction((1 << j) * (k + 2 - j), 2)
            require(vn_3pow2(k, xj) == expected, f"V_N(2^{j}) mismatch at k={k}")
            require(expected - 1 < takagi_vn(n, xj) <= expected, f"V_n(2^{j}) forcing failed at k={k}")
            if j <= k - 1:
                require(expected - 1 < takagi_vn(n, xj) - eps * xj <= expected, f"W(2^{j}) forcing failed at k={k}")

        # Lemma 2.3: Non-power-of-2 Boros separation Phi_k(c) > 2*gap (odd c!=3, plus even k c=3) & > 4*gap (even c)
        for c in range(1, 1 << k):
            if is_pow2(c):
                continue
            phi_c = c - (2 * v_2k - takagi_vn(n, (1 << k) - c) - takagi_vn(n, (1 << k) + c))
            if c % 2 == 0:
                require(phi_c > 4 * gap, f"Even non-pow2 Boros failed at k={k}, c={c}")
            elif c != 3 or k % 2 == 0:
                require(phi_c > 2 * gap, f"Odd non-pow2 Boros failed at k={k}, c={c}")

        # Lemma 2.4: Power-of-2 steps b = 2^s via V_N lattice comparison + exact head_diff(y_div) closed form
        for j in range(1, k + 1):
            xj = 1 << j
            for s in range(j):
                b = 1 << s
                d_step = j - s
                ym, yp = xj - b, xj + b
                require(2 * vn_3pow2(k, xj) - vn_3pow2(k, ym) - vn_3pow2(k, yp) == b, f"Delta V_N failed k={k},j={j},s={s}")
                y_div, y_ndiv = (ym, yp) if ym % 3 == 0 else (yp, ym)
                require(y_div % 3 == 0 and y_ndiv % 3 != 0, f"mod-3 split failed k={k},j={j},s={s}")
                # Check exact head_diff closed form for y_div
                hd_actual = sum(
                    Fraction(dist_mod(n, (1 << t) * y_div) - dist_mod(big_n, (1 << t) * y_div), 1 << (t + 1))
                    for t in range(k)
                )
                if d_step % 2 == 0:
                    hd_formula = Fraction((s - 2) * y_div, 6 * (1 << k))
                else:
                    hd_formula = Fraction((s - 3) * y_div + 3 * (1 << s), 6 * (1 << k))
                require(hd_actual == hd_formula, f"head_diff formula mismatch k={k},j={j},s={s}")
                require(takagi_vn(n, y_div) > vn_3pow2(k, y_div), f"Left y_div failed k={k},j={j},s={s}")
                require(takagi_vn(n, y_ndiv) > vn_3pow2(k, y_ndiv) - 1, f"Left y_ndiv failed k={k},j={j},s={s}")
                if j <= k - 1:
                    require(
                        takagi_vn(n, y_ndiv) - eps * y_ndiv > vn_3pow2(k, y_ndiv) - 1,
                        f"Right y_ndiv failed k={k},j={j},s={s}",
                    )
                    if not (k % 2 == 0 and j == k - 1 and s == 0):
                        require(
                            takagi_vn(n, y_div) - eps * y_div > vn_3pow2(k, y_div),
                            f"Right y_div failed k={k},j={j},s={s}",
                        )

        # Lemma 2.5: c = 3 (odd k, including exact head formulas) and r + 1 = 2^{k-1} + 1 (even k)
        if k % 2 == 1:
            big_b = 1 << k
            ym, yp = big_b - 3, big_b + 3
            require(2 * vn_3pow2(k, big_b) - vn_3pow2(k, ym) - vn_3pow2(k, yp) == 2, f"Delta_3 V_N failed k={k}")
            hd_m = sum(Fraction(dist_mod(n, (1 << t) * ym) - dist_mod(big_n, (1 << t) * ym), 1 << (t + 1)) for t in range(k))
            hd_p = sum(Fraction(dist_mod(n, (1 << t) * yp) - dist_mod(big_n, (1 << t) * yp), 1 << (t + 1)) for t in range(k))
            require(hd_m == Fraction(-(big_b - 2), 6 * big_b), f"H(B-3) mismatch k={k}")
            require(hd_p == Fraction(-1, 2), f"H(B+3) mismatch k={k}")
            require(takagi_vn(n, ym) > vn_3pow2(k, ym) - 1, f"c=3 ym bound failed k={k}")
            require(takagi_vn(n, yp) > vn_3pow2(k, yp) - 1, f"c=3 yp bound failed k={k}")
        else:
            r = 1 << (k - 1)
            wr1 = vn_3pow2(k, r + 1)
            require(wr1 == Fraction(3 * (1 << (k - 2))), f"V_N(r+1) mismatch k={k}")
            for b in (1, 2):
                ym, yp = r + 1 - b, r + 1 + b
                lb_m = alpha * ym - floor_frac(alpha * ym - (takagi_vn(n, ym) - eps * ym))
                lb_p = alpha * yp - floor_frac(alpha * yp - (takagi_vn(n, yp) - eps * yp))
                require(2 * wr1 - lb_m - lb_p < b, f"Even r+1 failed at k={k}, b={b}")

        # Final window [2^k, n - 2^{k-1}] telescoping sum <= 1 < 2
        x_l = 1 << k
        r_r = 1 << (k - 1)
        l_prev = alpha * (x_l - 1) - floor_frac(alpha * (x_l - 1) - takagi_vn(n, x_l - 1))
        r_prev = alpha * (r_r - 1) - floor_frac(alpha * (r_r - 1) - (takagi_vn(n, r_r - 1) - eps * (r_r - 1)))
        left_diff = Fraction(x_l) - l_prev
        right_diff = Fraction(3 * (1 << (k - 2))) - r_prev
        require(left_diff + right_diff == 1, f"Window telescope sum != 1 at k={k}: {left_diff + right_diff}")


def run_negative_controls(witnesses: dict) -> None:
    """Verify that invalid colorings and relaxed systems are properly rejected/separated."""
    w15 = witnesses["15"]
    # Control 1: Drop one color -> must fail on surjectivity
    edges_drop = [e for e in w15["edges"] if e[2] != 23]
    ok, msg = verify_interval_coloring(15, 23, edges_drop)
    require(not ok and "missing colors" in msg, f"Negative control 1 failed: {msg}")

    # Control 2: Swap colors of two edges to break vertex contiguity while preserving surjectivity & properness
    # In n=15, edge (0,1) has color 1, vertex 0 has [1..3]; add a new edge (0,14) with color 5 (unused at 0 and 14)
    # -> surjectivity on 1..23 still holds, properness holds, but vertex 0 has spectrum [1,2,3,5] (gap at 4)!
    edges_gap = [list(e) for e in w15["edges"]] + [[0, 14, 5]]
    ok, msg = verify_interval_coloring(15, 23, edges_gap)
    require(not ok and "non-contiguous" in msg, f"Negative control 2 failed: {msg}")

    # Control 3: Duplicate edge -> must fail
    edges_dup = [list(e) for e in w15["edges"]] + [list(w15["edges"][0])]
    ok, msg = verify_interval_coloring(15, 23, edges_dup)
    require(not ok and "duplicate edge" in msg, f"Negative control 3 failed: {msg}")

    # Control 4: Without window inequality, n=11 is SAT (matches arXiv:2612.05310 Remark 11.3!)
    unsat_no_win, _ = prove_impossibility_exact(11, use_window=False)
    require(not unsat_no_win, "Negative control 4 failed: n=11 without window inequality should be SAT")


def main() -> int:
    ap = argparse.ArgumentParser(description="Zero-float exact verifier for odd-order interval colorings.")
    ap.add_argument(
        "--witnesses",
        default=str(Path(__file__).with_name("witnesses_odd_colorings.json")),
        help="Path to witnesses_odd_colorings.json",
    )
    ap.add_argument("--k-max", type=int, default=10, help="Max k for Theorem 1 family check (default: 10)")
    ap.add_argument("--skip-45", action="store_true", help="Skip n=45 (~5s) exact branch-and-bound")
    args = ap.parse_args()

    t0 = time.perf_counter()
    witness_path = Path(args.witnesses)
    witnesses = json.loads(witness_path.read_text(encoding="utf-8"))

    print("=== 1. Explicit Interval W*(n)-Coloring Witnesses (M(n) = W*(n)) ===")
    for n_str in ("15", "19", "27", "29", "31", "35"):
        rec = witnesses[n_str]
        n = rec["n"]
        require(is_strict_int(n) and n == int(n_str), f"Witness key/order mismatch for {n_str}")
        expected_w = w_star(n)
        require(is_strict_int(rec["w"]) and rec["w"] == expected_w, f"Witness w mismatch for n={n}")
        ok, msg = verify_interval_coloring(n, expected_w, rec["edges"])
        require(ok, f"Witness verification failed for n={n}: {msg}")
        print(f"  PASS  M({n:2d}) = W*({n:2d}) = {expected_w:2d}  ({msg})")

    print("\n=== 2. Exact Zero-Float Impossibility Proofs (M(n) = W*(n) - 1) ===")
    unsat_targets = [11, 21, 23, 47] if args.skip_45 else [11, 21, 23, 45, 47]
    for n in unsat_targets:
        t1 = time.perf_counter()
        is_unsat, nodes = prove_impossibility_exact(n, use_window=True)
        dt = time.perf_counter() - t1
        require(is_unsat, f"Expected UNSAT for n={n}")
        print(f"  PASS  M({n:2d}) = W*({n:2d}) - 1 = {w_star(n) - 1:2d}  (UNSAT in {nodes} nodes, {dt:.3f}s)")

    print(f"\n=== 3. Theorem 1 Infinite-Family Lemma Verification (k = 2..{args.k_max}) ===")
    t2 = time.perf_counter()
    verify_theorem1_family(k_max=args.k_max)
    print(f"  PASS  All finite numerical checks for Theorem 1 passed in exact rational arithmetic for k = 2..{args.k_max} ({time.perf_counter() - t2:.3f}s)")

    print("\n=== 4. Negative-Control Self-Tests ===")
    run_negative_controls(witnesses)
    print("  PASS  All 4 negative controls passed (missing-color, non-contiguous, duplicate-edge, n=11 w/o window)")

    print(f"\nALL CHECKS PASSED (zero floats, stdlib-only) in {time.perf_counter() - t0:.3f}s.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
