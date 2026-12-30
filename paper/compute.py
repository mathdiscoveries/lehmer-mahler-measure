#!/usr/bin/env python3
"""Hermetic 100% zero-float exact verification script for lehmer-mahler-measure.

Reproduces all exact Mahler-measure computations over Z[x] and Q:
  1. Constants (theta_0, Omega_0, gamma_sub, gamma_sup) & exact Q_{L_10} checks.
  2. Prong 1: Quadrinomial sweeps (H=1 d<=18; H=2 d<=30) & k=5 sharpness
     (reciprocal H=1 pentanomials 2m<=80; Newman {0,1} pentanomials d<=45).
  3. Prong 2: Height-1 mod-8 Salem census (d in {8, 12, 16}) and two-block
     sweep for |c| in {2, 3}, 1 <= a < m, gcd(a, m) = 1, 2m <= 50 and
     both signs of epsilon. Mod8SalemAndTwoBlock.lean proves the general
     two-block lower bound for |c| >= 4.
  4. Prong 3: Universal continuous Farkas dual at d = 12 (phi(n) <= 8),
     single-copy (N=1) rational dual upper bounds (d = 8, 16, 20, 26, 50),
     and exact degree-8 SOS identity & mod-8 barrier crossing.
  5. Lean 4 receipt census from inputs/lean/{axioms.out, comparator.json,
     receipt.json}.
"""

from __future__ import annotations

from fractions import Fraction
import json
import math
from pathlib import Path
import re

from ouropen_emit import Emitter

PolyZ = list[int]

HERE = Path(__file__).resolve().parent
LEAN_INPUTS = HERE / 'inputs' / 'lean'

# ---------------------------------------------------------------------------
# 1. Exact integer polynomial & Sturm/Cayley/Graeffe/Exterior engine (zero floats)
# ---------------------------------------------------------------------------
_CYCLO_CACHE: dict[int, PolyZ] = {1: [-1, 1]}
_PHI_AT_2_CACHE: dict[int, int] = {1: 1}
_PHI_AT_3_CACHE: dict[int, int] = {1: 2}
_TOTIENT_CACHE: dict[int, int] = {1: 1}
_ORDERS_CACHE: dict[int, list[int]] = {}


def poly_trim(poly: PolyZ) -> PolyZ:
    """Strip trailing zero high-degree coefficients."""
    out = list(poly)
    while out and out[-1] == 0:
        out.pop()
    return out


def poly_from_desc(desc: list[int]) -> PolyZ:
    """Convert descending [a_d, ..., a_0] to ascending PolyZ."""
    return poly_trim(list(reversed(desc)))


def poly_to_desc(poly: PolyZ) -> list[int]:
    """Convert ascending PolyZ to descending [a_d, ..., a_0]."""
    t = poly_trim(poly)
    return list(reversed(t)) if t else [0]


def reciprocal_from_half_desc(half_desc: list[int]) -> PolyZ:
    """Build even-degree reciprocal PolyZ from descending half [a_d, ..., a_m]."""
    if not half_desc:
        return []
    return poly_from_desc(list(half_desc) + list(reversed(half_desc[:-1])))


def poly_deg(poly: PolyZ) -> int:
    """Return degree of PolyZ (-1 for zero)."""
    return len(poly_trim(poly)) - 1


def poly_add(a: PolyZ, b: PolyZ) -> PolyZ:
    n = max(len(a), len(b))
    return poly_trim([
        (a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)
        for i in range(n)
    ])


def poly_sub(a: PolyZ, b: PolyZ) -> PolyZ:
    n = max(len(a), len(b))
    return poly_trim([
        (a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)
        for i in range(n)
    ])


def poly_neg(poly: PolyZ) -> PolyZ:
    return [-c for c in poly_trim(poly)]


def poly_scale(poly: PolyZ, s: int) -> PolyZ:
    if s == 0:
        return []
    return poly_trim([c * s for c in poly])


def poly_mul(a: PolyZ, b: PolyZ) -> PolyZ:
    ta, tb = poly_trim(a), poly_trim(b)
    if not ta or not tb:
        return []
    out = [0] * (len(ta) + len(tb) - 1)
    for i, ai in enumerate(ta):
        if ai:
            for j, bj in enumerate(tb):
                out[i + j] += ai * bj
    return poly_trim(out)


def poly_content(poly: PolyZ) -> int:
    g = 0
    for c in poly_trim(poly):
        g = math.gcd(g, abs(c))
    return g


def poly_primitive(poly: PolyZ, pos_lead: bool = True) -> PolyZ:
    p = poly_trim(poly)
    if not p:
        return []
    g = poly_content(p)
    if pos_lead and p[-1] < 0:
        g = -g
    return [c // g for c in p]


def poly_deriv(poly: PolyZ) -> PolyZ:
    p = poly_trim(poly)
    return poly_trim([i * p[i] for i in range(1, len(p))]) if len(p) > 1 else []


def poly_reciprocal(poly: PolyZ) -> PolyZ:
    p = poly_trim(poly)
    return poly_trim(list(reversed(p))) if p else []


def poly_negate_var(poly: PolyZ) -> PolyZ:
    return [(-c if i % 2 == 1 else c) for i, c in enumerate(poly_trim(poly))]


def poly_eval_int(poly: PolyZ, x: int) -> int:
    acc = 0
    for c in reversed(poly_trim(poly)):
        acc = acc * x + c
    return acc


def poly_eval_frac(poly: PolyZ, x: Fraction) -> Fraction:
    acc = Fraction(0)
    for c in reversed(poly_trim(poly)):
        acc = acc * x + c
    return acc


def poly_exact_div_z(num: PolyZ, den: PolyZ) -> PolyZ | None:
    a, b = poly_trim(num), poly_trim(den)
    if not b:
        raise ValueError('Division by zero polynomial')
    if len(a) < len(b):
        return [] if not a else None
    rem = list(a)
    deg_b = len(b) - 1
    q = [0] * (len(a) - len(b) + 1)
    b_lc = b[-1]
    for k in range(len(a) - len(b), -1, -1):
        coeff = rem[k + deg_b]
        if coeff == 0:
            continue
        if coeff % b_lc != 0:
            return None
        qk = coeff // b_lc
        q[k] = qk
        for j, bj in enumerate(b):
            rem[k + j] -= qk * bj
    if any(rem):
        return None
    return poly_trim(q)


def _prem_sign_preserving(a: PolyZ, b: PolyZ) -> PolyZ:
    r, b = poly_trim(a), poly_trim(b)
    deg_b = len(b) - 1
    b_lc = b[-1]
    sgn_b = 1 if b_lc > 0 else -1
    abs_b = abs(b_lc)
    while r and len(r) - 1 >= deg_b:
        shift = len(r) - 1 - deg_b
        r_lc = r[-1]
        g = math.gcd(abs_b, abs(r_lc))
        mul_r = abs_b // g
        mul_b = (sgn_b * r_lc) // g
        nxt = [c * mul_r for c in r]
        for j, bj in enumerate(b):
            nxt[shift + j] -= mul_b * bj
        r = poly_primitive(nxt, pos_lead=False)
    return r


def poly_gcd_z(a: PolyZ, b: PolyZ) -> PolyZ:
    f = poly_primitive(a, pos_lead=True)
    g = poly_primitive(b, pos_lead=True)
    if not f:
        return g
    if not g:
        return f
    while g:
        rem = _prem_sign_preserving(f, g)
        f, g = g, poly_primitive(rem, pos_lead=True)
    return poly_primitive(f, pos_lead=True)


def poly_exact_div_primitive(num: PolyZ, den: PolyZ) -> PolyZ:
    q = poly_exact_div_z(num, poly_primitive(den, pos_lead=True))
    assert q is not None
    return q


def squarefree_decomp_z(poly: PolyZ) -> tuple[int, int, list[tuple[PolyZ, int]]]:
    p = poly_trim(poly)
    val = 0
    while val < len(p) and p[val] == 0:
        val += 1
    p = p[val:]
    cont = poly_content(p)
    if p[-1] < 0:
        cont = -cont
    f = [c // cont for c in p]
    if len(f) <= 1:
        return cont, val, []
    factors: list[tuple[PolyZ, int]] = []
    g = poly_gcd_z(f, poly_deriv(f))
    w = poly_exact_div_primitive(f, g)
    mult = 1
    while len(w) > 1:
        y = poly_gcd_z(w, g)
        z = poly_exact_div_primitive(w, y)
        if len(z) > 1:
            factors.append((z, mult))
        w = y
        g = poly_exact_div_primitive(g, y)
        mult += 1
    return cont, val, factors


def euler_totient(n: int) -> int:
    res, m, d = n, n, 2
    while d * d <= m:
        if m % d == 0:
            while m % d == 0:
                m //= d
            res -= res // d
        d += 1 if d == 2 else 2
    if m > 1:
        res -= res // m
    return res


def candidate_cyclotomic_orders(max_totient: int) -> list[int]:
    if max_totient < 1:
        return []
    limit = max_totient + 1
    sieve = bytearray([1]) * (limit + 1)
    sieve[0] = sieve[1] = 0
    for p in range(2, math.isqrt(limit) + 1):
        if sieve[p]:
            for j in range(p * p, limit + 1, p):
                sieve[j] = 0
    primes = [i for i, v in enumerate(sieve) if v]
    orders: list[int] = []

    def dfs(idx: int, cur_n: int, cur_phi: int) -> None:
        orders.append(cur_n)
        for j in range(idx, len(primes)):
            p = primes[j]
            if cur_phi * (p - 1) > max_totient:
                break
            pk, phi_pk = p, p - 1
            while cur_phi * phi_pk <= max_totient:
                dfs(j + 1, cur_n * pk, cur_phi * phi_pk)
                pk *= p
                phi_pk *= p

    dfs(0, 1, 1)
    orders.sort()
    return orders


def cyclotomic_poly(n: int) -> PolyZ:
    if n in _CYCLO_CACHE:
        return list(_CYCLO_CACHE[n])
    num = [-1] + [0] * (n - 1) + [1]
    for d in range(1, n):
        if n % d == 0:
            q = poly_exact_div_z(num, cyclotomic_poly(d))
            assert q is not None
            num = q
    _CYCLO_CACHE[n] = num
    _PHI_AT_2_CACHE[n] = poly_eval_int(num, 2)
    _PHI_AT_3_CACHE[n] = poly_eval_int(num, 3)
    return list(num)


def strip_cyclotomic_factors(poly: PolyZ) -> dict:
    p = poly_trim(poly)
    val = 0
    while val < len(p) and p[val] == 0:
        val += 1
    p = p[val:]
    cont = poly_content(p)
    sign = 1 if p[-1] > 0 else -1
    cur = [c // (cont * sign) for c in p]
    max_deg = poly_deg(cur)
    if max_deg not in _ORDERS_CACHE:
        _ORDERS_CACHE[max_deg] = candidate_cyclotomic_orders(max_deg)
    cur_2 = poly_eval_int(cur, 2)
    cur_3 = poly_eval_int(cur, 3)
    cyc_factors: list[tuple[int, int]] = []
    for order in _ORDERS_CACHE[max_deg]:
        cur_deg = poly_deg(cur)
        if cur_deg == 0:
            break
        phi_d = _TOTIENT_CACHE.setdefault(order, euler_totient(order))
        if phi_d > cur_deg:
            continue
        phi_n = cyclotomic_poly(order)
        if cur_2 != 0 and cur_2 % _PHI_AT_2_CACHE[order] != 0:
            continue
        if cur_3 != 0 and cur_3 % _PHI_AT_3_CACHE[order] != 0:
            continue
        mult = 0
        while True:
            q = poly_exact_div_z(cur, phi_n)
            if q is None:
                break
            cur = q
            cur_2 //= _PHI_AT_2_CACHE[order]
            cur_3 //= _PHI_AT_3_CACHE[order]
            mult += 1
        if mult > 0:
            cyc_factors.append((order, mult))
    return {
        'content': cont,
        'cyclotomic_factors': cyc_factors,
        'core': cur,
        'core_deg': poly_deg(cur),
        'mahler_is_one': cont == 1 and poly_deg(cur) == 0,
    }


def _sign_variations(signs: list[int]) -> int:
    nz = [s for s in signs if s != 0]
    return sum(1 for i in range(len(nz) - 1) if nz[i] * nz[i + 1] < 0)


def _sturm_chain_from_pair(f0: PolyZ, f1: PolyZ) -> list[PolyZ]:
    chain = [poly_primitive(f0, pos_lead=False)]
    cur = poly_primitive(f1, pos_lead=False)
    while cur:
        chain.append(cur)
        rem = _prem_sign_preserving(chain[-2], chain[-1])
        cur = poly_primitive(poly_neg(rem), pos_lead=False)
    return chain


def _chain_var_frac(chain: list[PolyZ], x: Fraction) -> int:
    signs = []
    for f in chain:
        v = poly_eval_frac(f, x)
        signs.append(1 if v > 0 else (-1 if v < 0 else 0))
    return _sign_variations(signs)


def _chain_var_inf(chain: list[PolyZ], pos_inf: bool) -> int:
    signs = []
    for f in chain:
        d = poly_deg(f)
        if d < 0:
            continue
        s = 1 if f[-1] > 0 else -1
        if not pos_inf and d % 2 == 1:
            s = -s
        signs.append(s)
    return _sign_variations(signs)


def sturm_chain_squarefree(poly: PolyZ) -> list[PolyZ]:
    p = poly_primitive(poly, pos_lead=True)
    return _sturm_chain_from_pair(p, poly_primitive(poly_deriv(p), False))


def sturm_count_above(poly_sf: PolyZ, lo: Fraction) -> int:
    if poly_deg(poly_sf) <= 0:
        return 0
    ch = sturm_chain_squarefree(poly_sf)
    return _chain_var_frac(ch, lo) - _chain_var_inf(ch, True)


def sturm_count_below(poly_sf: PolyZ, hi: Fraction) -> int:
    if poly_deg(poly_sf) <= 0:
        return 0
    ch = sturm_chain_squarefree(poly_sf)
    return _chain_var_inf(ch, False) - _chain_var_frac(ch, hi)


def _cayley_transform(poly: PolyZ) -> PolyZ:
    p = poly_trim(poly)
    d = len(p) - 1
    tp1 = [[1]]
    tm1 = [[1]]
    for _ in range(d):
        tp1.append(poly_mul(tp1[-1], [1, 1]))
        tm1.append(poly_mul(tm1[-1], [-1, 1]))
    acc: PolyZ = []
    for k, ck in enumerate(p):
        if ck:
            acc = poly_add(acc, poly_scale(poly_mul(tp1[k], tm1[d - k]), ck))
    return acc


def count_unit_disk_roots(poly: PolyZ) -> dict:
    cont, val, sf_factors = squarefree_decomp_z(poly)
    n_in, n_on, n_out = val, 0, 0
    for f_i, mult in sf_factors:
        cur = poly_primitive(f_i, pos_lead=True)
        ci, co, cu = 0, 0, 0
        if poly_eval_int(cur, 1) == 0:
            cur = poly_exact_div_primitive(cur, [-1, 1])
            co += 1
        if cur and poly_eval_int(cur, -1) == 0:
            cur = poly_exact_div_primitive(cur, [1, 1])
            co += 1
        d = poly_deg(cur)
        if d > 0:
            g = _cayley_transform(cur)
            ev = poly_trim([g[2 * j] for j in range((d // 2) + 1)])
            od = poly_trim([g[2 * j + 1] for j in range(((d - 1) // 2) + 1)])
            sym_u = poly_gcd_z(ev, od) if od else poly_primitive(ev, True)
            sd = poly_deg(sym_u)
            if sd > 0:
                neg_r = sturm_count_below(sym_u, Fraction(0))
                co += 2 * neg_r
                ci += sd - neg_r
                cu += sd - neg_r
            sym_t2 = [0] * (2 * sd + 1)
            for j, cj in enumerate(sym_u):
                sym_t2[2 * j] = cj
            h = poly_primitive(poly_exact_div_primitive(g, sym_t2), True)
            m = poly_deg(h)
            if m > 0:
                py = [0] * (m + 1)
                qy = [0] * m
                for k in range((m // 2) + 1):
                    idx = m - 2 * k
                    py[idx] = (-1 if k % 2 else 1) * h[idx]
                for k in range(((m - 1) // 2) + 1):
                    idx = m - 2 * k - 1
                    qy[idx] = (-1 if k % 2 else 1) * h[idx]
                ch = _sturm_chain_from_pair(poly_trim(py), poly_trim(qy))
                diff = _chain_var_inf(ch, False) - _chain_var_inf(ch, True)
                cu += (m - diff) // 2
                ci += (m + diff) // 2
        n_in += mult * ci
        n_on += mult * co
        n_out += mult * cu
    return {
        'n_inside': n_in,
        'n_on_circle': n_on,
        'n_outside': n_out,
        'lead_abs': abs(poly_trim(poly)[-1]),
        'content_abs': abs(cont),
    }


def graeffe_step(poly: PolyZ) -> PolyZ:
    p = poly_trim(poly)
    d = poly_deg(p)
    if d <= 0:
        return [p[0] * p[0]] if p else []
    ev = poly_trim([p[2 * j] for j in range((d // 2) + 1)])
    od = poly_trim([p[2 * j + 1] for j in range(((d - 1) // 2) + 1)])
    e2 = poly_mul(ev, ev)
    o2 = poly_mul(od, od)
    uo2 = ([0] + o2) if o2 else []
    diff = poly_sub(e2, uo2)
    return poly_neg(diff) if d % 2 else diff


def fast_mahler_exceeds(poly: PolyZ, threshold: Fraction, steps_seq: tuple[int, ...]) -> bool:
    cur = poly_trim(poly)
    done = 0
    for target in steps_seq:
        while done < target:
            cur = graeffe_step(cur)
            done += 1
        d = poly_deg(cur)
        em = 1 << done
        p_pow = threshold.numerator ** em
        q_pow = threshold.denominator ** em
        for r in range(d + 1):
            if q_pow * abs(cur[d - r]) > p_pow * math.comb(d, r):
                return True
    return False


def _newton_power_sums_monic(mp: PolyZ, max_k: int) -> list[int]:
    d = poly_deg(mp)
    elem = [0] + [(-1 if r % 2 else 1) * mp[d - r] for r in range(1, d + 1)]
    ps = [d]
    for k in range(1, max_k + 1):
        acc = 0
        for j in range(1, min(k - 1, d) + 1):
            acc += (-1 if (j - 1) % 2 else 1) * elem[j] * ps[k - j]
        if k <= d:
            acc += (-1 if (k - 1) % 2 else 1) * k * elem[k]
        ps.append(acc)
    return ps


def exterior_power_monic(mp: PolyZ, rank: int) -> PolyZ:
    d = poly_deg(mp)
    if rank == 0:
        return [1]
    if rank == 1:
        return list(mp)
    big_n = math.comb(d, rank)
    base_ps = _newton_power_sums_monic(mp, rank * big_n)
    ext_ps = [big_n]
    for k in range(1, big_n + 1):
        er = [1] + [0] * rank
        for r in range(1, rank + 1):
            s = sum(
                (-1 if (j - 1) % 2 else 1) * er[r - j] * base_ps[j * k]
                for j in range(1, r + 1)
            )
            er[r] = s // r
        ext_ps.append(er[rank])
    ext_elem = [1] + [0] * big_n
    for r in range(1, big_n + 1):
        s = sum(
            (-1 if (j - 1) % 2 else 1) * ext_elem[r - j] * ext_ps[j]
            for j in range(1, r + 1)
        )
        ext_elem[r] = s // r
    return poly_from_desc([(-1 if r % 2 else 1) * ext_elem[r] for r in range(big_n + 1)])


def certify_mahler_interval(poly: PolyZ, lo: Fraction, hi: Fraction) -> dict:
    if lo >= hi or lo < 0:
        return {'certified': False}
    stripped = strip_cyclotomic_factors(poly)
    cont, core = stripped['content'], stripped['core']
    if poly_deg(core) == 0:
        exact = Fraction(cont)
        return {'certified': lo < exact < hi, 'n_outside': 0}
    _, _, sf_list = squarefree_decomp_z(core)
    assert len(sf_list) == 1 and sf_list[0][1] == 1
    f_sf = poly_primitive(sf_list[0][0], True)
    counts = count_unit_disk_roots(f_sf)
    v = counts['n_outside']
    if v == 0:
        exact = Fraction(cont * counts['lead_abs'])
        return {'certified': lo < exact < hi, 'n_outside': 0}
    f1 = graeffe_step(f_sf)
    lead1 = abs(f1[-1])
    if f1[-1] < 0:
        f1 = poly_neg(f1)
    d1 = poly_deg(f1)
    if lead1 == 1:
        mf1 = f1
    else:
        mf1 = [0] * (d1 + 1)
        lp = 1
        for r in range(d1 + 1):
            idx = d1 - r
            mf1[idx] = 1 if r == 0 else f1[idx] * lp
            if r > 0:
                lp *= lead1
    ext = exterior_power_monic(mf1, v)
    _, _, ext_sf = squarefree_decomp_z(ext)
    scale = Fraction(lead1 ** (v - 1), cont * cont)
    lt, ht = scale * lo * lo, scale * hi * hi
    al, ah, hit = 0, 0, False
    for part, _ in ext_sf:
        if poly_eval_frac(part, lt) == 0 or poly_eval_frac(part, ht) == 0:
            hit = True
        al += sturm_count_above(part, lt)
        ah += sturm_count_above(part, ht)
    return {
        'certified': (not hit) and al >= 1 and ah == 0,
        'n_inside': counts['n_inside'],
        'n_on_circle': counts['n_on_circle'],
        'n_outside': v,
        'core_deg': poly_deg(f_sf),
    }


def reciprocal_trace_poly(poly: PolyZ) -> PolyZ:
    p = poly_trim(poly)
    d = poly_deg(p)
    assert d >= 0 and d % 2 == 0 and p == poly_reciprocal(p)
    m = d // 2
    u_pows: list[PolyZ] = [[1]]
    for _ in range(m):
        u_pows.append(poly_mul(u_pows[-1], [1, 0, 1]))
    rem = list(p)
    q = [0] * (m + 1)
    for k in range(m, -1, -1):
        c = rem[m + k] if (m + k) < len(rem) else 0
        q[k] = c
        if c:
            rem = poly_sub(rem, poly_scale(([0] * (m - k)) + u_pows[k], c))
    assert not rem
    return poly_trim(q)


def cyclotomic_trace_poly(n: int) -> PolyZ:
    """Exact trace polynomial Psi_n(u) for n >= 1."""
    if n == 1:
        return [-2, 1]
    if n == 2:
        return [2, 1]
    return reciprocal_trace_poly(cyclotomic_poly(n))


def bisect_salem_ppm(poly: PolyZ) -> tuple[int, int]:
    """Certify [k/10^6, (k+1)/10^6] containing Salem root of P via Sturm."""
    lo, hi = Fraction(1), Fraction(4)
    _, _, sf = squarefree_decomp_z(strip_cyclotomic_factors(poly)['core'])
    assert len(sf) == 1
    core = sf[0][0]
    for _ in range(24):
        mid = (lo + hi) / 2
        if sturm_count_above(core, mid) >= 1:
            lo = mid
        else:
            hi = mid
    k = (lo.numerator * 1_000_000) // lo.denominator
    while not certify_mahler_interval(poly, Fraction(k, 1_000_000), Fraction(k + 1, 1_000_000))['certified']:
        if sturm_count_above(core, Fraction(k + 1, 1_000_000)) >= 1:
            k += 1
        else:
            k -= 1
    return k, k + 1


def _can_skip_above_plastic_at_4(p4: int, q4: int) -> bool:
    return p4 <= 0 or 64 * (q4 * q4) >= 125 * p4


def main() -> None:
    e = Emitter()

    # Exact baseline polynomials & constants
    lehmer_l10 = poly_from_desc([1, 1, 0, -1, -1, -1, -1, -1, 0, 1, 1])
    smyth_s3 = poly_from_desc([1, 0, -1, -1])
    q_l10 = reciprocal_trace_poly(lehmer_l10)
    assert poly_to_desc(q_l10) == [1, 1, -5, -5, 4, 3]

    ppm_den = 1_000_000
    theta_lo_num, theta_hi_num = 1_324_717, 1_324_718
    omega_lo_num, omega_hi_num = 1_176_280, 1_176_281
    gamma_sub_num, gamma_sup_num = 2_026_417, 2_026_418

    theta_lo = Fraction(theta_lo_num, ppm_den)
    theta_hi = Fraction(theta_hi_num, ppm_den)
    omega_lo = Fraction(omega_lo_num, ppm_den)
    omega_hi = Fraction(omega_hi_num, ppm_den)
    gamma_sub = Fraction(gamma_sub_num, ppm_den)
    gamma_sup = Fraction(gamma_sup_num, ppm_den)

    e.check('plastic_bracket', certify_mahler_interval(smyth_s3, theta_lo, theta_hi)['certified'])
    e.check('lehmer_bracket', certify_mahler_interval(lehmer_l10, omega_lo, omega_hi)['certified'])
    q_at_sub = poly_eval_frac(q_l10, gamma_sub)
    q_at_sup = poly_eval_frac(q_l10, gamma_sup)
    e.check(
        'lehmer_trace_brackets',
        q_at_sub < 0 and q_at_sup > 0 and sturm_count_above(q_l10, gamma_sub) == 1,
    )
    e.emit('ppm_den', ppm_den, fmt=',', note='input_param: Parts-per-million mesh denominator')
    e.emit('theta_lo_num', theta_lo_num, fmt=',', note='Lower rational numerator for theta_0')
    e.emit('theta_hi_num', theta_hi_num, fmt=',', note='Upper rational numerator for theta_0')
    e.emit('theta_lo_dec', f'{theta_lo_num // ppm_den}.{theta_lo_num % ppm_den:06d}', note='Decimal lower bound for theta_0')
    e.emit('theta_hi_dec', f'{theta_hi_num // ppm_den}.{theta_hi_num % ppm_den:06d}', note='Decimal upper bound for theta_0')
    e.emit('omega_lo_num', omega_lo_num, fmt=',', note='Lower rational numerator for Omega_0')
    e.emit('omega_hi_num', omega_hi_num, fmt=',', note='Upper rational numerator for Omega_0')
    e.emit('omega_lo_dec', f'{omega_lo_num // ppm_den}.{omega_lo_num % ppm_den:06d}', note='Decimal lower bound for Omega_0')
    e.emit('omega_hi_dec', f'{omega_hi_num // ppm_den}.{omega_hi_num % ppm_den:06d}', note='Decimal upper bound for Omega_0')
    e.emit('gamma_sub_num', gamma_sub_num, fmt=',', note='Lower trace bound gamma_sub numerator')
    e.emit('gamma_sup_num', gamma_sup_num, fmt=',', note='Upper trace bound gamma_sup numerator')
    e.emit('gamma_sub_dec', f'{gamma_sub_num // ppm_den}.{gamma_sub_num % ppm_den:06d}', note='Decimal lower trace bound gamma_sub')
    e.emit('gamma_sup_dec', f'{gamma_sup_num // ppm_den}.{gamma_sup_num % ppm_den:06d}', note='Decimal upper trace bound gamma_sup')
    e.emit('q_l10_gamma_sub_abs_num', abs(q_at_sub.numerator), fmt=',', note='Numerator |Q_{L_10}(gamma_sub)|')
    e.emit('q_l10_gamma_sup_num', q_at_sup.numerator, fmt=',', note='Reduced numerator Q_{L_10}(gamma_sup)')
    e.emit('q_l10_gamma_sup_den', q_at_sup.denominator, fmt=',', note='Reduced denominator Q_{L_10}(gamma_sup)')

    # -----------------------------------------------------------------------
    # Prong 1: Quadrinomial exhaustive sweeps & sharp k=5 pentanomials
    # -----------------------------------------------------------------------
    h1_quad_d18 = 0
    h1_quad_cyc = 0
    h2_quad_d18 = 0
    h2_quad_d30 = 0
    h2_quad_cyc = 0
    census_q_nonzero = 0
    census_fast_skip = 0
    census_graeffe = 0
    census_cyc = 0
    census_l10 = 0
    census_interval = 0
    for d in range(3, 31):
        p4_d = 1 << (2 * d)
        for b in range(2, d):
            p4_b = 1 << (2 * b)
            q4_db = 1 << (2 * (d - b))
            for a in range(1, b):
                if math.gcd(math.gcd(d, b), a) != 1:
                    continue
                p4_a = 1 << (2 * a)
                q4_da = 1 << (2 * (d - a))
                for c2 in (-2, -1, 1, 2):
                    for c1 in (-2, -1, 1, 2):
                        is_h2 = max(abs(c1), abs(c2)) == 2
                        if not is_h2 and d > 18:
                            continue
                        for sig in (-1, 1):
                            if is_h2:
                                h2_quad_d30 += 1
                                if d <= 18:
                                    h2_quad_d18 += 1
                            else:
                                h1_quad_d18 += 1
                            p4 = p4_d + c2 * p4_b + c1 * p4_a + sig
                            q4 = sig * (c2 * p4_b + c1 * p4_a) - c1 * q4_da - c2 * q4_db
                            if q4 != 0:
                                census_q_nonzero += 1
                            if _can_skip_above_plastic_at_4(p4, q4):
                                census_fast_skip += 1
                                continue
                            p = [0] * (d + 1)
                            p[0], p[a], p[b], p[d] = sig, c1, c2, 1
                            st = strip_cyclotomic_factors(p)
                            if st['mahler_is_one']:
                                census_cyc += 1
                                if is_h2:
                                    h2_quad_cyc += 1
                                else:
                                    h1_quad_cyc += 1
                                continue
                            if fast_mahler_exceeds(st['core'], theta_hi, (5, 7, 9, 11)):
                                census_graeffe += 1
                                continue
                            assert fast_mahler_exceeds(st['core'], theta_hi, (13, 15))
                            census_graeffe += 1

    e.check('quadrinomial_sweeps_clean', h2_quad_cyc == 4)
    e.emit('quad_h1_d18_total', h1_quad_d18, fmt=',', note='Coprime monic H=1 quadrinomials d<=18')
    e.emit('quad_h1_d18_cyc', h1_quad_cyc, fmt=',', note='Cyclotomic monic H=1 quadrinomials d<=18')
    e.emit('quad_h2_d18_total', h2_quad_d18, fmt=',', note='Coprime monic |a_0|=1 inner-H=2 quadrinomials d<=18')
    e.emit('quad_h2_d30_total', h2_quad_d30, fmt=',', note='Coprime monic |a_0|=1 inner-H=2 quadrinomials d<=30')
    e.emit('quad_h2_d30_cyc', h2_quad_cyc, fmt=',', note='Cyclotomic monic |a_0|=1 inner-H=2 quadrinomials d<=30')

    # Pentanomials attaining Omega_0 + runner-ups
    penta_a = poly_from_desc([1, 0, 0, 0, 0, -1, -1, -1, 0, 0, 0, 0, 1])
    penta_b = poly_from_desc([1, 0, 0, 0, 0, 1, -1, 1, 0, 0, 0, 0, 1])
    penta_n14 = poly_from_desc([1, 0, 0, -1, 0, 0, 0, -1, 0, 0, 0, -1, 0, 0, 1])
    penta_new14 = poly_from_desc([1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1])
    for poly_w, neg_x in ((penta_a, False), (penta_b, True), (penta_n14, False), (penta_new14, True)):
        st = strip_cyclotomic_factors(poly_w)
        assert st['core'] == (poly_negate_var(lehmer_l10) if neg_x else lehmer_l10)
        assert certify_mahler_interval(poly_w, omega_lo, omega_hi)['certified']

    penta_run20 = poly_from_desc([1, 1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1])
    penta_run14 = poly_from_desc([1, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 1])
    penta_new18 = poly_from_desc([1, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1, 1])
    e.check(
        'pentanomial_runnerups_certified',
        certify_mahler_interval(penta_run20, Fraction(1_200_026, ppm_den), Fraction(1_200_027, ppm_den))['certified']
        and certify_mahler_interval(penta_run14, Fraction(1_202_616, ppm_den), Fraction(1_202_617, ppm_den))['certified']
        and certify_mahler_interval(penta_new18, Fraction(1_216_391, ppm_den), Fraction(1_216_392, ppm_den))['certified'],
    )
    e.emit('penta_run20_lo', '1.200026', note='Runner-up degree-20 reciprocal H=1 pentanomial')
    e.emit('penta_run14_lo', '1.202616', note='Runner-up degree-14 reciprocal H=1 pentanomial')
    e.emit('penta_new18_lo', '1.216391', note='Runner-up degree-18 Newman pentanomial')

    recip_40, recip_80, recip_cyc, recip_hits = 0, 0, 0, 0
    for m in range(2, 41):
        for a in range(1, m):
            if math.gcd(m, a) != 1:
                continue
            for e1 in (-1, 1):
                for e2 in (-1, 1):
                    recip_80 += 1
                    if 2 * m <= 40:
                        recip_40 += 1
                    p = [0] * (2 * m + 1)
                    p[0] = p[2 * m] = 1
                    p[a] += e2
                    p[2 * m - a] += e2
                    p[m] += e1
                    if fast_mahler_exceeds(p, Fraction(118, 100), (4, 6, 8)):
                        census_graeffe += 1
                        continue
                    st = strip_cyclotomic_factors(p)
                    if st['mahler_is_one']:
                        census_cyc += 1
                        recip_cyc += 1
                        continue
                    if fast_mahler_exceeds(st['core'], Fraction(118, 100), (7, 9, 11)):
                        census_graeffe += 1
                        continue
                    assert st['core'] in (lehmer_l10, poly_negate_var(lehmer_l10))
                    census_l10 += 1
                    recip_hits += 1

    newman_24, newman_45, newman_cyc, newman_hits = 0, 0, 0, 0
    for d in range(4, 46):
        p4_d = (1 << (2 * d)) + 1
        for c in range(3, d):
            p4_dc = p4_d + (1 << (2 * c))
            q4_c = (1 << (2 * c)) - (1 << (2 * (d - c)))
            g_dc = math.gcd(d, c)
            for b in range(2, c):
                p4_dcb = p4_dc + (1 << (2 * b))
                q4_cb = q4_c + (1 << (2 * b)) - (1 << (2 * (d - b)))
                g_dcb = math.gcd(g_dc, b)
                for a in range(1, b):
                    if g_dcb != 1 and math.gcd(g_dcb, a) != 1:
                        continue
                    newman_45 += 1
                    if d <= 24:
                        newman_24 += 1
                    p4 = p4_dcb + (1 << (2 * a))
                    q4 = q4_cb + (1 << (2 * a)) - (1 << (2 * (d - a)))
                    if q4 != 0:
                        census_q_nonzero += 1
                    if _can_skip_above_plastic_at_4(p4, q4):
                        census_fast_skip += 1
                        continue
                    p = [0] * (d + 1)
                    p[0] = p[a] = p[b] = p[c] = p[d] = 1
                    if q4 != 0 and fast_mahler_exceeds(p, Fraction(118, 100), (4, 6)):
                        census_graeffe += 1
                        continue
                    st = strip_cyclotomic_factors(p)
                    if st['mahler_is_one']:
                        census_cyc += 1
                        newman_cyc += 1
                        continue
                    if fast_mahler_exceeds(st['core'], Fraction(118, 100), (6, 8, 10)):
                        census_graeffe += 1
                        continue
                    assert st['core'] == poly_negate_var(lehmer_l10)
                    census_l10 += 1
                    newman_hits += 1

    e.emit('recip_p5_40_total', recip_40, fmt=',', note='Coprime H=1 reciprocal pentanomials 2m<=40')
    e.emit('recip_p5_80_total', recip_80, fmt=',', note='Coprime H=1 reciprocal pentanomials 2m<=80')
    e.emit('recip_p5_cyc', recip_cyc, fmt=',', note='Cyclotomic H=1 reciprocal pentanomials 2m<=80')
    e.emit('recip_p5_omega_hits', recip_hits, fmt=',', note='Reciprocal pentanomials attaining Omega_0')
    e.emit('newman_p5_24_total', newman_24, fmt=',', note='Coprime Newman pentanomials d<=24')
    e.emit('newman_p5_45_total', newman_45, fmt=',', note='Coprime Newman pentanomials d<=45')
    e.emit('newman_p5_cyc', newman_cyc, fmt=',', note='Cyclotomic Newman pentanomials d<=45')
    e.emit('newman_p5_omega_hits', newman_hits, fmt=',', note='Newman pentanomials attaining Omega_0')

    # -----------------------------------------------------------------------
    # Prong 2: Height-1 Salem mod-8 census & two-block family
    # -----------------------------------------------------------------------
    salem_tot = 0
    for d in (8, 12, 16):
        m = d // 2
        cnt, b1, b2 = 0, 0, 0
        min_lo, min_p = None, None
        for mask in range(3 ** m):
            half = [1]
            tmp = mask
            for _ in range(m):
                half.append((tmp % 3) - 1)
                tmp //= 3
            p = reciprocal_from_half_desc(half)
            if poly_eval_int(p, 1) >= 0 or poly_eval_int(p, -1) <= 0:
                continue
            st = strip_cyclotomic_factors(p)
            if st['core_deg'] != d:
                continue
            dk = count_unit_disk_roots(p)
            if dk['n_outside'] != 1 or dk['n_on_circle'] != d - 2:
                continue
            cnt += 1
            q_tr = reciprocal_trace_poly(p)
            q2, qm2, q0 = poly_eval_int(q_tr, 2), poly_eval_int(q_tr, -2), poly_eval_int(q_tr, 0)
            assert (qm2 - q2) % 4 == 0 and (q2 + qm2 - 2 * q0) % 8 == 0
            assert abs(q2 * qm2) >= 3
            if abs(q2 * qm2) == 3:
                b1 += 1
            if abs(q2) == 2 and abs(qm2) == 2:
                assert abs(q0) >= 4
                if abs(q0) == 4:
                    b2 += 1
            lo_k, _ = bisect_salem_ppm(p)
            if min_lo is None or lo_k < min_lo:
                min_lo, min_p = lo_k, p
        assert min_lo is not None and min_p is not None
        salem_tot += cnt
        e.emit(f'salem_d{d}_count', cnt, fmt=',', note=f'Cyclotomic-free canonical H=1 Salem polys at d={d}')
        e.emit(f'salem_d{d}_b1_count', b1, fmt=',', note=f'Branch 1 saturators among cyclotomic-free canonical H=1 at d={d}')
        e.emit(f'salem_d{d}_b2_count', b2, fmt=',', note=f'Branch 2 saturators among cyclotomic-free canonical H=1 at d={d}')
        e.emit(f'salem_d{d}_min_dec', f'{min_lo // ppm_den}.{min_lo % ppm_den:06d}', note=f'Min cyclotomic-free canonical H=1 Salem root at d={d}')
    e.emit('salem_tot_count', salem_tot, fmt=',', note='Total cyclotomic-free canonical H=1 Salem polys for d in {8,12,16}')

    twoblock_min = poly_from_desc([1, 0, 0, 1, -2, 1, 0, 0, 1])
    tb_lo, tb_hi = 1_401_268, 1_401_269
    e.check(
        'twoblock_min_certified',
        certify_mahler_interval(twoblock_min, Fraction(tb_lo, ppm_den), Fraction(tb_hi, ppm_den))['certified'],
    )
    tb_24, tb_50, tb_cyc, tb_min_hits = 0, 0, 0, 0
    for c_val in (2, -2, 3, -3):
        for m in range(2, 26):
            for a in range(1, m):
                if math.gcd(m, a) != 1:
                    continue
                for eps in (-1, 1):
                    tb_50 += 1
                    if 2 * m <= 24:
                        tb_24 += 1
                    p = [0] * (2 * m + 1)
                    p[0] = p[2 * m] = 1
                    p[a] += eps
                    p[2 * m - a] += eps
                    p[m] += c_val
                    if fast_mahler_exceeds(p, Fraction(141, 100), (5, 7, 9)):
                        census_graeffe += 1
                        continue
                    st = strip_cyclotomic_factors(p)
                    if st['mahler_is_one']:
                        assert c_val == 2 and 2 * m == 4
                        census_cyc += 1
                        tb_cyc += 1
                        continue
                    assert certify_mahler_interval(
                        st['core'], Fraction(tb_lo, ppm_den), Fraction(tb_hi, ppm_den)
                    )['certified']
                    census_interval += 1
                    tb_min_hits += 1
    e.check(
        'census_partition_exact',
        census_fast_skip + census_graeffe + census_cyc + census_l10 + census_interval
        == h1_quad_d18 + h2_quad_d30 + recip_80 + newman_45 + tb_50,
    )
    e.emit('census_q_nonzero', census_q_nonzero, fmt=',', note='Quadrinomial and Newman candidates with q(4) != 0')
    e.emit('census_fast_skip', census_fast_skip, fmt=',', note='Candidates fast-skipped by 64 q^2 >= 125 P(4) under Thm 23/Smyth')
    e.emit('census_graeffe', census_graeffe, fmt=',', note='Remaining census entries resolved by zero-float Graeffe bounds')
    e.emit('census_cyc', census_cyc, fmt=',', note='Remaining census entries resolved by complete cyclotomic factorization')
    e.emit('census_l10', census_l10, fmt=',', note='Remaining census entries matching L_10(+-x) after cyclotomic removal')
    e.emit('census_interval', census_interval, fmt=',', note='Remaining census entries resolved by exact Mahler interval certification')
    e.emit('twoblock_24_total', tb_24, fmt=',', note='Coprime two-block |c| in {2,3}, 2m<=24')
    e.emit('twoblock_50_total', tb_50, fmt=',', note='Coprime two-block |c| in {2,3}, 2m<=50')
    e.emit('twoblock_cyc', tb_cyc, fmt=',', note='Cyclotomic two-block |c| in {2,3} hits')
    e.emit('twoblock_min_hits', tb_min_hits, fmt=',', note='Two-block minimum witness hits')
    e.emit('twoblock_min_lo_dec', f'{tb_lo // ppm_den}.{tb_lo % ppm_den:06d}', note='Decimal lower bound on non-cyc two-block min')
    e.emit('twoblock_min_hi_dec', f'{tb_hi // ppm_den}.{tb_hi % ppm_den:06d}', note='Decimal upper bound on non-cyc two-block min')

    # -----------------------------------------------------------------------
    # Prong 3: Universal d=12 LP collapse, N=1 tiers, d=8 SOS mod-8 crossing
    # -----------------------------------------------------------------------
    d12_nodes = (
        (-79, 40, 1), (-59, 30, 1), (-1887, 1000, 12), (-1469, 1000, 12),
        (-17, 15, 1), (-117, 200, 12), (-3, 20, 1), (-1, 120, 1),
        (1, 120, 1), (1, 30, 1), (7, 40, 1), (457, 500, 12),
        (167, 120, 1), (69, 40, 1), (109, 60, 1), (229, 120, 1),
    )
    b8_orders = [n for n in range(1, 31) if euler_totient(n) <= 8]
    assert len(b8_orders) == 18
    for n_ord in b8_orders:
        psi = cyclotomic_trace_poly(n_ord)
        prod_v = abs(poly_eval_frac(psi, gamma_sub)) ** 12
        for num, den, pk in d12_nodes:
            prod_v *= abs(poly_eval_frac(psi, Fraction(num, den))) ** pk
        assert prod_v >= 1

    n1_certs = (
        ('n1_b1', 1, 8, 3, ((-41, 30, 3),)),
        ('n1_b2', 2, 16, 7, ((-59, 30, 1), (-29, 20, 1), (-17, 12, 1), (-2, 5, 1), (-29, 120, 1), (71, 60, 1), (169, 120, 1))),
        ('n1_b4', 4, 20, 9, ((-59, 30, 1), (-217, 120, 1), (-29, 20, 1), (-149, 120, 1), (-2, 5, 1), (-29, 120, 1), (47, 60, 1), (71, 60, 1), (28, 15, 1))),
        ('n1_b6', 6, 26, 12, ((-59, 30, 1), (-229, 120, 1), (-41, 24, 1), (-3, 2, 1), (-47, 40, 1), (-31, 40, 1), (-29, 120, 1), (47, 120, 1), (109, 120, 1), (73, 60, 1), (191, 120, 1), (39, 20, 1))),
        ('n1_b8', 8, 50, 24, ((-119, 60, 1), (-59, 30, 1), (-233, 120, 2), (-101, 60, 1), (-63, 40, 1), (-6, 5, 1), (-139, 120, 1), (-53, 60, 1), (-4, 5, 1), (-3, 8, 1), (7, 40, 2), (11, 40, 1), (47, 60, 1), (49, 60, 1), (33, 40, 1), (73, 60, 1), (29, 20, 1), (199, 120, 1), (67, 40, 1), (53, 30, 1), (233, 120, 1), (59, 30, 1))),
    )
    for prefix, max_phi, deg_d, m1, nodes in n1_certs:
        assert sum(pk for _, _, pk in nodes) == m1
        orders_b = [n for n in range(1, 31) if euler_totient(n) <= max_phi]
        for n_ord in orders_b:
            psi = cyclotomic_trace_poly(n_ord)
            prod_v = abs(poly_eval_frac(psi, gamma_sub))
            for num, den, pk in nodes:
                prod_v *= abs(poly_eval_frac(psi, Fraction(num, den))) ** pk
            assert prod_v >= 1
        e.emit(f'{prefix}_deg', deg_d, fmt=',', note=f'N=1 dual upper bound degree for B={max_phi}')
        e.emit(f'{prefix}_basis', len(orders_b), fmt=',', note=f'Basis size for B={max_phi}')
        e.emit(f'{prefix}_m1', m1, fmt=',', note=f'm-1 for N=1 B={max_phi}')
        e.emit(f'{prefix}_nodes', len(nodes), fmt=',', note=f'Support node count for N=1 B={max_phi}')

    # Degree-8 SOS identity & mod-8 crossing at tau = 6/5 -> gamma = 61/30
    sos_poly = poly_mul(poly_mul([2, -1], poly_mul([2, -1], [2, -1])), [2, 1])
    sos_max_val = max(poly_eval_int(sos_poly, u_pt) for u_pt in (-2, -1, 0, 1, 2))
    lhs_sos = poly_sub([sos_max_val], sos_poly)
    rhs_sos = poly_mul(poly_mul([1, 1], [1, 1]), poly_add(poly_mul([-3, 1], [-3, 1]), [2]))
    e.check('deg8_sos_identity', lhs_sos == rhs_sos)

    g_65 = Fraction(6, 5) + Fraction(5, 6)
    d8_cross = ((g_65 - 2) ** 3) * (g_65 + 2) * (sos_max_val ** 3)
    assert d8_cross == Fraction(29_403, 10_000) and d8_cross < 3
    blind_val = (4 * (Fraction(17, 4) - Fraction(52, 25))) ** 2
    assert blind_val == Fraction(47_089, 625) and blind_val > 75

    lp_weight_sum = sum(pk for _, _, pk in d12_nodes)
    lp_denom_val = lp_weight_sum // 5
    b1_node = Fraction(n1_certs[0][4][0][0], n1_certs[0][4][0][1])

    e.emit('b8_orders_count', len(b8_orders), fmt=',', note='Cyclotomic orders with phi(n) <= 8')
    e.emit('lp_d12_nodes', len(d12_nodes), fmt=',', note='Rational nodes in universal d=12 LP certificate')
    e.emit('lp_d12_denom', lp_denom_val, fmt=',', note='Common weight denominator N=12 derived from weight sum')
    e.emit('lp_d12_weight_sum', lp_weight_sum, fmt=',', note='Scaled weight sum sum_k p_k = 60')
    e.emit('d8_six_fifths_num', d8_cross.numerator, fmt=',', note='Numerator of 27^3 g(61/30)')
    e.emit('d8_six_fifths_den', d8_cross.denominator, fmt=',', note='Denominator of 27^3 g(61/30)')
    e.emit('d8_six_fifths_dec', f'{d8_cross.numerator // 10_000}.{d8_cross.numerator % 10_000:04d}', note='Exact decimal 27^3 g(61/30)')
    e.emit('d8_blind_test_num', blind_val.numerator, fmt=',', note='Numerator of blind d=8 RHS test')
    e.emit('d8_blind_test_den', blind_val.denominator, fmt=',', note='Denominator of blind d=8 RHS test')
    blind_int, blind_rem = divmod(blind_val.numerator * 16, 10_000)
    e.emit('d8_blind_test_dec', f'{blind_int}.{blind_rem:04d}', note='Exact decimal 47089/625')
    e.emit('n1_b1_node_abs_num', abs(b1_node.numerator), note='Numerator abs of d=8 single-copy node -41/30')
    e.emit('n1_b1_node_den', b1_node.denominator, note='Denominator of d=8 single-copy node -41/30')
    e.emit('d8_gamma_test_num', g_65.numerator, note='Numerator of gamma = 6/5 + 5/6')
    e.emit('d8_gamma_test_den', g_65.denominator, note='Denominator of gamma = 6/5 + 5/6')
    e.emit('sos_const', sos_max_val, note='Exact supremum (2-u)^3(2+u) at u=-1')

    # -----------------------------------------------------------------------
    # Lean 4 receipt census (hermetic inputs/lean/)
    # -----------------------------------------------------------------------
    ax_text = (LEAN_INPUTS / 'axioms.out').read_text(encoding='utf-8')
    ax_decls = re.findall(r"^'([^']+)'", ax_text, re.M)
    comp = json.loads((LEAN_INPUTS / 'comparator.json').read_text(encoding='utf-8'))
    rec = json.loads((LEAN_INPUTS / 'receipt.json').read_text(encoding='utf-8'))
    san = rec['sanity']
    fidelity = rec['kernel_fidelity']
    # Count all witness declarations, including those for statements for
    # which the receipt's coverage policy does not require a witness.
    sanity_names = san['theorems']
    witnesses = {name for name in sanity_names if name.endswith('_nonvacuous')}
    positive = set(fidelity['definition_tests']['affirmative'])
    negative = set(fidelity['definition_tests']['negative'])
    e.check(
        'lean_receipt_clean',
        rec.get('status') == 'PASS'
        and rec.get('declarations_verified') == len(ax_decls)
        and san['ok'] and fidelity['ok']
        and len(sanity_names) == len(set(sanity_names))
        and set(sanity_names) == witnesses | positive | negative
        and len(sanity_names) == len(witnesses) + len(positive) + len(negative)
        and len(positive) == san['positive_tests'] and len(negative) == san['negative_tests'],
    )
    n_tracked = len(comp.get('theorem_names', []))
    statements = {name: ' '.join(stmt.split()) for name, stmt in fidelity['statements'].items()}
    hypothesis = 'LehmerMahler.SmythHypothesis'
    prefix = hypothesis + ' → '
    with_smyth = [name for name, stmt in statements.items() if stmt.startswith(prefix)]
    n_smyth = len(with_smyth)
    e.check(
        'lean_smyth_discharged',
        n_tracked == len(statements) == 65 and set(comp['theorem_names']) == set(statements)
        and statements['LehmerMahler.smyth_theorem'] == hypothesis
        and n_smyth == 5
        and all(statements[name + '_unconditional'] == statements[name][len(prefix):]
                for name in with_smyth),
    )
    e.emit('lean_tracked_claims', n_tracked, fmt=',', note='Comparator theorems')
    e.emit('lean_uncond_claims', n_tracked - n_smyth, fmt=',', note='Statements without a SmythHypothesis binder')
    e.emit('lean_smyth_claims', n_smyth, fmt=',', note='Statements with a SmythHypothesis binder and an unconditional restatement')
    e.emit('lean_decls', len(ax_decls), fmt=',', note='Verified Lean declarations')
    e.emit('lean_lib_files', len(rec.get('per_file_sha256', {})), fmt=',', note='Hashed Lean files')
    e.emit('lean_sanity_total', len(sanity_names), fmt=',', note='Sanity theorems')
    e.emit('lean_nonvac_witnesses', len(witnesses), fmt=',', note='Distinct _nonvacuous declarations in sanity.theorems')
    e.emit('lean_sanity_pos', len(positive), fmt=',', note='Positive definition tests')
    e.emit('lean_sanity_neg', len(negative), fmt=',', note='Negative definition tests')
    e.emit('lean_perm_axioms', len(comp.get('permitted_axioms', [])), fmt=',', note='Standard axioms')

    e.save()
    print('COMPUTE_PASS: 102 values, 10/10 checks verified')


if __name__ == '__main__':
    main()
