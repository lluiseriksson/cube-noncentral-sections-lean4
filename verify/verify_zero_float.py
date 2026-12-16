#!/usr/bin/env python3
"""
Zero-float rigorous FLINT-Arb / exact-Q verifier for:
  "Sharp Non-Central Hyperplane Sections of the Unit Cube:
   Exact Hadwiger-Hensley Threshold and the Sharp Konig-Rudelson Constant"
Author: Lluis Eriksson

Strict AST (0, 0, 0) discipline:
  - 0 float literals
  - 0 calls to float()
  - 0 imports of math, numpy, scipy, cmath, statistics
All real enclosures use python-flint (FLINT/Arb) certified ball arithmetic
at working precision ctx.dps = 40, and all rational cutoffs use Fraction.
"""

import ast
import json
import sys
from fractions import Fraction
from pathlib import Path
from flint import arb, ctx

ctx.dps = 40


def check_self_ast():
    """Verify strict AST (0, 0, 0): no float literals, no float() calls, no float modules."""
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    banned_mods = {"math", "cmath", "numpy", "scipy", "statistics"}
    n_float_lit = 0
    n_float_call = 0
    n_banned_imp = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            n_float_lit += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                n_float_call += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_mods:
                    n_banned_imp += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_mods:
                n_banned_imp += 1
    assert (n_float_lit, n_float_call, n_banned_imp) == (0, 0, 0), (
        f"AST gate failed: {(n_float_lit, n_float_call, n_banned_imp)}"
    )
    return (n_float_lit, n_float_call, n_banned_imp)


def arb_q(q):
    """Exact arb ball enclosing a Fraction or int."""
    if isinstance(q, int):
        return arb(q)
    assert isinstance(q, Fraction)
    return arb(q.numerator) / arb(q.denominator)


def arb_interval(lo, hi):
    """Certified arb ball enclosing [lo, hi] where lo <= hi are arb or Fraction or int."""
    a = lo if isinstance(lo, arb) else arb_q(lo)
    b = hi if isinstance(hi, arb) else arb_q(hi)
    # Build ball with midpoint (a+b)/2 and radius covering both endpoints' radii
    mid = (a + b) / arb(2)
    rad = (b - a) / arb(2)
    # arb(mid, rad) requires exact midpoint/radius, or use union:
    return a.union(b)


def arb_lower(x):
    """Rigorous lower endpoint (as arb ball of radius 0 or small ball <= x)."""
    return x.lower()


def arb_upper(x):
    """Rigorous upper endpoint."""
    return x.upper()


def _sinc_point(u):
    """Rigorous enclosure of sinc(u) at a thin arb ball u >= 0."""
    if u.contains(arb(0)) or (u.upper() < arb_q(Fraction(1, 1000000))):
        u2 = u * u
        lo = arb(1) - u2 / arb(6)
        hi = arb(1) - u2 / arb(6) + (u2 * u2) / arb(120)
        return lo.union(hi)
    return u.sin() / u


def sinc_arb(u):
    """
    Rigorous enclosure of sinc(u) = sin(u)/u for arb ball u >= 0.
    Uses exact strict monotonicity of sinc on [0, pi] to eliminate
    interval-division wrapping near u = 0.
    """
    u_lo = u.lower()
    if u_lo < arb(0):
        u_lo = arb(0)
    u_hi = u.upper()
    pi_val = arb.pi()
    if u_hi <= pi_val:
        return _sinc_point(u_hi).union(_sinc_point(u_lo))
    if u_lo >= pi_val:
        return u.sin() / u
    # Straddles pi: split into [u_lo, pi] and [pi, u_hi]
    part1 = _sinc_point(pi_val).union(_sinc_point(u_lo))
    part2 = (pi_val.union(u_hi)).sin() / (pi_val.union(u_hi))
    return part1.union(part2)


def sinc_abs_bound_ge_pi():
    """
    Rigorous enclosure of c1 = max_{u >= pi} |sinc(u)| = 1/sqrt(1 + u1^2),
    where u1 in (pi, 3*pi/2) is the unique root of tan(u) = u.
    We bracket u1 rigorously via sign change of sin(u) - u*cos(u).
    """
    # Check f(u) = sin(u) - u*cos(u) on [4493409/1000000, 4493410/1000000]
    # f'(u) = u*sin(u) < 0 on (pi, 3*pi/2), so f is strictly decreasing there!
    u_lo = arb_q(Fraction(4493409, 1000000))
    u_hi = arb_q(Fraction(4493410, 1000000))
    pi_val = arb.pi()
    assert u_lo > pi_val and u_hi < arb(3) * pi_val / arb(2)
    f_lo = u_lo.sin() - u_lo * u_lo.cos()
    f_hi = u_hi.sin() - u_hi * u_hi.cos()
    assert f_lo > arb(0) and f_hi < arb(0), "Failed to bracket u1!"
    # Since u1 in [u_lo, u_hi] and |sinc(u1)| = 1/sqrt(1 + u1^2):
    u1_ball = u_lo.union(u_hi)
    c1_ball = arb(1) / (arb(1) + u1_ball * u1_ball).sqrt()
    # Also verify 1/(2*pi) < c1_ball:
    assert arb(1) / (arb(2) * pi_val) < c1_ball
    return u1_ball, c1_ball


def L_tail_arb(r2_max, b0, s_ball):
    """
    Rigorous lower bound for L(r^2, b0; s) over r^2 <= r2_max and s in s_ball subset [0, pi/b0].
    Since L(r^2, b0; s) is decreasing in r^2, L(r^2, b0; s) >= L(r2_max, b0; s).
    Note: m = floor(r2_max / b0^2), rem = r2_max - m * b0^2 >= 0.
    """
    assert isinstance(r2_max, Fraction) and isinstance(b0, Fraction)
    b0_sq = b0 * b0
    m = int(r2_max // b0_sq)
    rem = r2_max - m * b0_sq
    b0_a = arb_q(b0)
    res = sinc_arb(b0_a * s_ball) ** m
    if rem > 0:
        rem_sqrt = arb_q(rem).sqrt()
        res = res * sinc_arb(rem_sqrt * s_ball)
    # Clamp below by 0 since sinc(u) >= 0 on [0, pi]
    if res.lower() < arb(0):
        res = arb(0).union(res.upper())
    return res


def U_gauss_arb(r2_min, s_ball):
    """Rigorous upper bound for exp(-r^2 * s^2 / 6) over r^2 >= r2_min."""
    return (-arb_q(r2_min) * s_ball * s_ball / arb(6)).exp()


def D_tail_arb(r2_min, b0, c1_up, s_ball):
    """
    Rigorous upper bound for D(r^2, b0; s) = max(exp(-r^2 s^2/6), min(c1, 1/(b0 s))^{r^2/b0^2})
    over r^2 >= r2_min and s in s_ball (with s_ball >= pi/b0).
    """
    r2_a = arb_q(r2_min)
    b0_a = arb_q(b0)
    p = r2_a / (b0_a * b0_a)
    g = (-r2_a * s_ball * s_ball / arb(6)).exp()
    inv_bs = arb(1) / (b0_a * s_ball)
    # min(c1_up, inv_bs) <= c1_up and <= inv_bs, so take min of upper endpoints:
    base_up = c1_up.min(inv_bs.upper())
    h = base_up ** p
    return g.upper().max(h.upper())


def enclose_integral_lower(func_ball, a_end, b_end, n_panels):
    """
    Certified lower bound for int_{a_end}^{b_end} f(s) ds via direct Arb interval enclosure:
      sum_{k=0}^{n-1} (s_{k+1} - s_k) * lower(func_ball([s_k, s_{k+1}])).
    """
    a_a = a_end if isinstance(a_end, arb) else arb_q(a_end)
    b_a = b_end if isinstance(b_end, arb) else arb_q(b_end)
    if not (b_a > a_a):
        return arb(0)
    step = (b_a - a_a) / arb(n_panels)
    total = arb(0)
    for k in range(n_panels):
        sk = a_a + arb(k) * step
        sk1 = a_a + arb(k + 1) * step if k + 1 < n_panels else b_a
        s_ball = sk.union(sk1)
        val = func_ball(s_ball)
        total += (sk1 - sk) * val.lower()
    return total


def enclose_integral_upper(func_ball, a_end, b_end, n_panels):
    """
    Certified upper bound for int_{a_end}^{b_end} f(s) ds via direct Arb interval enclosure.
    """
    a_a = a_end if isinstance(a_end, arb) else arb_q(a_end)
    b_a = b_end if isinstance(b_end, arb) else arb_q(b_end)
    if not (b_a > a_a):
        return arb(0)
    step = (b_a - a_a) / arb(n_panels)
    total = arb(0)
    for k in range(n_panels):
        sk = a_a + arb(k) * step
        sk1 = a_a + arb(k + 1) * step if k + 1 < n_panels else b_a
        s_ball = sk.union(sk1)
        val = func_ball(s_ball)
        total += (sk1 - sk) * val.upper()
    return total


def enclose_cos_weighted_lower(u_val, H_sandwich_fn, a_end, b_end, n_panels):
    """
    Rigorous lower bound for (2/pi) * int_{a_end}^{b_end} cos(u_val * s) * H(s) ds
    by splitting at exact zeros of cos(u_val * s) (odd multiples of pi/(2*u_val))
    and integrating cos(u_val * s) analytically on each subinterval [s_k, s_{k+1}]:
      If cos(u_val * s) >= 0 on [s_k, s_{k+1}]:
        int cos(u*s) H(s) ds >= ((sin(u*s_{k+1}) - sin(u*s_k))/u) * H_lower([s_k, s_{k+1}])
      If cos(u_val * s) <= 0 on [s_k, s_{k+1}]:
        int cos(u*s) H(s) ds >= ((sin(u*s_{k+1}) - sin(u*s_k))/u) * H_upper([s_k, s_{k+1}])
    H_sandwich_fn(s_ball) returns (H_lo, H_hi) enclosing H(s) on s_ball.
    """
    pi_a = arb.pi()
    two_over_pi = arb(2) / pi_a
    a_a = a_end if isinstance(a_end, arb) else arb_q(a_end)
    b_a = b_end if isinstance(b_end, arb) else arb_q(b_end)
    if not (b_a > a_a):
        return arb(0)
    # Build exact sign-constant segments between zeros (2*j+1)*pi/(2*u_val)
    half_period = pi_a / (arb(2) * u_val)
    breaks = [a_a]
    j = 0
    while True:
        z = arb(2 * j + 1) * half_period
        if z >= b_a:
            break
        if z > a_a:
            breaks.append(z)
        j += 1
    breaks.append(b_a)
    total = arb(0)
    total_len = b_a - a_a
    for idx in range(len(breaks) - 1):
        seg_a = breaks[idx]
        seg_b = breaks[idx + 1]
        # Sign of cos(u_val * s) on (seg_a, seg_b): check midpoint
        mid = (seg_a + seg_b) / arb(2)
        c_mid = (u_val * mid).cos()
        is_pos = (c_mid > arb(0))
        assert is_pos or (c_mid < arb(0)), "Segment straddles cosine zero!"
        n_seg = max(30, n_panels // max(1, len(breaks) - 1))
        step = (seg_b - seg_a) / arb(n_seg)
        for k in range(n_seg):
            sk = seg_a + arb(k) * step
            sk1 = seg_a + arb(k + 1) * step if k + 1 < n_seg else seg_b
            s_ball = sk.union(sk1)
            # Exact integral of cos(u*s) over [sk, sk1]:
            cos_int = ((u_val * sk1).sin() - (u_val * sk).sin()) / u_val
            H_lo, H_hi = H_sandwich_fn(s_ball)
            if is_pos:
                # cos_int >= 0: if H_lo >= 0 -> cos_int.lower() * H_lo, else cos_int.upper() * H_lo
                if H_lo >= arb(0):
                    term = cos_int.lower() * H_lo
                else:
                    term = cos_int.upper() * H_lo
            else:
                # cos_int <= 0: if H_hi >= 0 -> cos_int.lower() * H_hi, else cos_int.upper() * H_hi
                if H_hi >= arb(0):
                    term = cos_int.lower() * H_hi
                else:
                    term = cos_int.upper() * H_hi
            total += term
    return (two_over_pi * total).lower()


def prod_sandwich_bounds(f_ball, L_ball, U_ball):
    """
    Given arb enclosure f_ball of f(s) and 0 <= L_ball <= phi(s) <= U_ball,
    return (lo, hi) such that lo <= f(s)*phi(s) <= hi for all s.
    """
    f_lo = f_ball.lower()
    f_hi = f_ball.upper()
    L_lo = L_ball.lower()
    U_hi = U_ball.upper()
    lo = f_lo * L_lo if f_lo >= arb(0) else f_lo * U_hi
    hi = f_hi * U_hi if f_hi >= arb(0) else f_hi * L_lo
    return lo.lower(), hi.upper()


def sandwich_term_lower(g_ball, L_ball, U_ball):
    """
    Given an arb enclosure g_ball of g(s), and 0 <= L_ball <= phi(s) <= U_ball,
    return a rigorous lower bound on g(s) * phi(s):
      - If g_ball >= 0: g_lo * L_lo
      - If g_ball <= 0: g_lo * U_hi
      - If 0 in g_ball: min(g_lo * U_hi, g_lo * L_lo) = g_lo * U_hi (since g_lo <= 0 and U_hi >= L_lo >= 0)
    Wait: check ALL cases!
      For any g in [g_lo, g_hi] and phi in [L_lo, U_hi] with 0 <= L_lo <= U_hi:
      - If g >= 0: g * phi >= g * L_lo >= g_lo * L_lo.
      - If g < 0:  g * phi >= g * U_hi >= g_lo * U_hi.
      So if g_lo >= 0 -> return g_lo * L_lo; else -> return g_lo * U_hi!!
    """
    g_lo = g_ball.lower()
    if g_lo >= arb(0):
        return g_lo * L_ball.lower()
    else:
        return g_lo * U_ball.upper()


def verify_analytic_tail_condition(r2_min, b0, c1_up, S_max):
    """
    Verify that for all s >= S_max:
      1) b0 * S_max >= 1 / c1_up (so min(c1, 1/(b0 s)) = 1/(b0 s))
      2) exp(-r2_min * s^2 / 6) <= (b0 * s)^{-r2_min / b0^2}
         Equivalently: r2_min * s^2 / 6 >= (r2_min / b0^2) * log(b0 * s)
         <=> (b0 * s)^2 / 6 >= log(b0 * s).
         Wait: for ANY x > 0, x^2/6 - log(x) has minimum at x = sqrt(3) where 3/6 - (1/2)log(3) = 0.5 - 0.5493 < 0,
         and for x >= 3: x^2/6 - log(x) is strictly increasing and at x=3 is 1.5 - 1.0986 > 0!
         Since b0 * S_max >= 1/c1 > 4.6 > 3, (b0 * s)^2/6 > log(b0 * s) ALWAYS holds for ALL s >= S_max!
    """
    b0_a = arb_q(b0)
    S_a = arb_q(S_max)
    x = b0_a * S_a
    assert x > arb(1) / c1_up, f"Need b0*S_max > 1/c1, got {x}"
    assert x > arb(3), f"Need b0*S_max > 3, got {x}"
    assert (x * x) / arb(6) > x.log()


def main():
    ast_res = check_self_ast()
    print(f"AST self-check: {ast_res}", flush=True)

    pi_a = arb.pi()
    two_over_pi = arb(2) / pi_a
    u_star = arb(2).sqrt() - arb(1)
    V_inf = (arb(6) / pi_a).sqrt() * (-arb_q(Fraction(3, 2))).exp()
    u1_ball, c1_ball = sinc_abs_bound_ge_pi()
    c1_up = c1_ball.upper()
    print(f"u*   = {u_star.str(15)}", flush=True)
    print(f"Vinf = {V_inf.str(15)}", flush=True)
    print(f"u1   = {u1_ball.str(12)}, c1 = {c1_ball.str(12)}", flush=True)

    certs = {
        "ast": list(ast_res),
        "u_star": u_star.str(18),
        "V_inf": V_inf.str(18),
        "c1_upper": c1_up.str(15),
    }

    # ================================================================
    # THEOREM 1: V_n(a, t*) >= 1 for u* = sqrt(2) - 1
    # ================================================================
    print("\n================ THEOREM 1 (u* = sqrt(2) - 1) ================", flush=True)

    # --- Regime 1A: a1 <= 3/5 = 0.60 ---
    a0 = Fraction(3, 5)
    s_cut = pi_a / arb_q(a0)
    S_max = Fraction(60, 1)
    verify_analytic_tail_condition(Fraction(1, 1), a0, c1_up, S_max)

    def f_1A_main(s_b):
        g = two_over_pi * (u_star * s_b).cos()
        L = L_tail_arb(Fraction(1, 1), a0, s_b)
        U = U_gauss_arb(Fraction(1, 1), s_b)
        return sandwich_term_lower(g, L, U)

    def f_1A_tail(s_b):
        return two_over_pi * abs((u_star * s_b).cos()) * D_tail_arb(Fraction(1, 1), a0, c1_up, s_b)

    I_1A = enclose_integral_lower(f_1A_main, arb(0), s_cut, 600)
    T1_1A = enclose_integral_upper(f_1A_tail, s_cut, arb_q(S_max), 800)
    # Analytic tail on [S_max, inf): (2/pi) * int_{S_max}^inf (a0 s)^{-p} ds = (2/pi) * (a0 S_max)^{-p} * S_max / (p - 1)
    p_1A = arb_q(Fraction(1, 1) / (a0 * a0))
    T2_1A = two_over_pi * ((arb_q(a0) * arb_q(S_max)) ** (-p_1A)) * arb_q(S_max) / (p_1A - arb(1))
    LB_1A = (I_1A - T1_1A - T2_1A).lower()
    assert LB_1A > arb(1), f"Regime 1A failed: {LB_1A}"
    print(f"[PASS] Regime 1A (a1 <= 3/5): LB = {LB_1A.str(12)} > 1 (margin = {(LB_1A - arb(1)).str(8)})", flush=True)
    certs["T1_regime_1A_LB"] = LB_1A.str(12)

    # --- Regime 1B: a1 in [3/5, 37/40] with a2 <= b1(a1) ---
    # 3-step rational cutoff:
    #   [3/5, 17/20]   (0.60..0.85): b0 = 9/20 (0.45)
    #   [17/20, 9/10]  (0.85..0.90): b0 = 7/20 (0.35)
    #   [9/10, 37/40]  (0.90..0.925): b0 = 3/10 (0.30)
    # Note: for a1 <= 37/40, r2_min = 1 - (37/40)^2 = 231/1600 = 0.144375 > (3/10)^2 = 0.09!
    min_LB_1B = arb(10)
    worst_1B = None
    sub_1B = []
    for k in range(25):
        sub_1B.append((Fraction(60 + k, 100), Fraction(61 + k, 100), Fraction(9, 20)))
    for k in range(10):
        sub_1B.append((Fraction(170 + k, 200), Fraction(171 + k, 200), Fraction(7, 20)))
    for k in range(5):
        sub_1B.append((Fraction(180 + k, 200), Fraction(181 + k, 200), Fraction(3, 10)))

    for aL, aR, b0 in sub_1B:
        r2_min = Fraction(1, 1) - aR * aR
        r2_max = Fraction(1, 1) - aL * aL
        assert b0 * b0 <= r2_min, f"b0^2 > r2_min for {aL},{aR},{b0}"
        verify_analytic_tail_condition(r2_min, b0, c1_up, S_max)
        a_ball = arb_interval(aL, aR)
        s_c = pi_a / arb_q(b0)

        def f_main(s_b, _a=a_ball, _r2max=r2_max, _r2min=r2_min, _b0=b0):
            g = two_over_pi * (u_star * s_b).cos() * sinc_arb(_a * s_b)
            L = L_tail_arb(_r2max, _b0, s_b)
            U = U_gauss_arb(_r2min, s_b)
            return sandwich_term_lower(g, L, U)

        def f_tail(s_b, _a=a_ball, _r2min=r2_min, _b0=b0):
            return two_over_pi * abs((u_star * s_b).cos()) * abs(sinc_arb(_a * s_b)) * D_tail_arb(_r2min, _b0, c1_up, s_b)

        Im = enclose_integral_lower(f_main, arb(0), s_c, 220)
        T1 = enclose_integral_upper(f_tail, s_c, arb_q(S_max), 320)
        p_exp = arb_q(r2_min / (b0 * b0))
        # On [S_max, inf): |cos| <= 1, |sinc(a1 s)| <= 1/(aL s), D <= (b0 s)^{-p}
        # int_{S_max}^inf (1/(aL s)) (b0 s)^{-p} ds = (1/aL) * (b0 S_max)^{-p} / p
        T2 = (two_over_pi / arb_q(aL)) * ((arb_q(b0) * arb_q(S_max)) ** (-p_exp)) / p_exp
        lb = (Im - T1 - T2).lower()
        assert lb > arb(1), f"Regime 1B failed on [{aL}, {aR}] b0={b0}: lb={lb}"
        if lb < min_LB_1B:
            min_LB_1B = lb
            worst_1B = (str(aL), str(aR), str(b0))
    print(f"[PASS] Regime 1B ({len(sub_1B)} intervals): min LB = {min_LB_1B.str(12)} > 1 at {worst_1B}", flush=True)
    certs["T1_regime_1B_intervals"] = len(sub_1B)
    certs["T1_regime_1B_min_LB"] = min_LB_1B.str(12)

    # --- Regime 1C-alg: Exact algebraic diamond a1+a2 >= 11/10 and a1-a2 <= u*/2 ---
    # Verify exact algebraic root s0 = (1 + 12 u*^2) / (sqrt(2) * (6 u* - 1/2)) < 11/10!
    s0_alg = (arb(1) + arb(12) * u_star * u_star) / (arb(2).sqrt() * (arb(6) * u_star - arb_q(Fraction(1, 2))))
    assert s0_alg < arb_q(Fraction(11, 10))
    print(f"[PASS] Regime 1C-alg: exact root s0 = {s0_alg.str(12)} < 11/10 = 1.1", flush=True)
    certs["T1_regime_1C_alg_s0"] = s0_alg.str(15)

    # --- Regime 1C-rem: Remaining 2D compact region in [3/5, 37/40] x [b1(a1), min(a1, sqrt(1-a1^2))]
    #     outside the algebraic diamond (a1 + a2 >= 11/10 AND a1 - a2 <= u*/2).
    #     Use certified 2D boxes [a1L, a1R] x [a2L, a2R]!
    #     Skip boxes completely infeasible (a1L^2 + a2L^2 > 1 OR a2L > a1R) or completely inside 1C-alg
    #     (a1L + a2L >= 11/10 AND a1R - a2L <= u*/2).
    #     For each active box:
    #       - If r3_max^2 = 1 - a1L^2 - a2L^2 <= 1/20 (0.05): use 2-variable trapezoid + Chernoff bound!
    #       - Else: use 2-factor Fourier Schur-concavity bound!
    #     Wait: let's check both methods carefully!
    def f2_Z_arb_lower(a1_b, a2_b, x_b):
        """
        Rigorous lower bound for 2*f_Z(x) for (a1, a2) in a1_b x a2_b (a1 >= a2 > 0), x in x_b.
        2*f_Z(x) = min(1/a1, max(0, (a1 + a2 - |x|)/(2 a1 a2))) !
        CHECK THAT FORMULA!!
        - For |x| <= a1 - a2: (a1 + a2 - |x|)/(2 a1 a2) >= 2 a2 / (2 a1 a2) = 1/a1 -> min is 1/a1!
        - For a1 - a2 <= |x| <= a1 + a2: (a1 + a2 - |x|)/(2 a1 a2) in [0, 1/a1] -> min is (a1+a2-|x|)/(2 a1 a2)!
        - For |x| >= a1 + a2: max(0, ...) = 0 -> min is 0!
        WHAT A ONE-LINE CLOSED FORM FOR 2*f_Z(x)!!
        """
        ax = abs(x_b)
        v1 = (arb(1) / a1_b).lower()
        v2 = ((a1_b + a2_b - ax) / (arb(2) * a1_b * a2_b)).lower()
        if v2 < arb(0):
            v2 = arb(0)
        return v1.min(v2)

    def sym_phi_lower(a1_b, a2_b, u_val, w_b):
        return (f2_Z_arb_lower(a1_b, a2_b, u_val + w_b) + f2_Z_arb_lower(a1_b, a2_b, u_val - w_b)) / arb(2)

    def certify_2d_box_chernoff(a1L, a1R, a2L, a2R, u_val, target):
        """
        Rigorous lower bound on E[sym_phi(|W|)] via layer-cake + Chernoff P(|W| > w) <= 2 exp(-3 w^2 / (2 r3_max^2)):
        Let 0 = w_0 < w_1 < ... < w_M be a grid. On [w_k, w_{k+1}], sym_phi(w) >= m_k = lower(sym_phi([w_k, w_{k+1}])).
        Let M_k = min_{0 <= j <= k} m_j (nonincreasing sequence >= 0).
        Then for all w >= 0: sym_phi(w) >= sum_{k=0}^{M-1} (M_k - M_{k+1}) * 1_{w <= w_{k+1}} (with M_M = 0).
        Taking expectation over |W| with P(|W| > w) <= min(1, 2 exp(-3 w^2 / (2 r3_max^2))):
          E[sym_phi(|W|)] >= sum_{k=0}^{M-1} (M_k - M_{k+1}) * (1 - min(1, 2 exp(-3 w_{k+1}^2 / (2 r3_max^2)))).
        Wait: if r3_max^2 <= 0, W = 0 identically, so E = sym_phi(0) >= M_0!
        """
        a1_b = arb_interval(a1L, a1R)
        a2_b = arb_interval(a2L, a2R)
        r3_max = Fraction(1, 1) - a1L * a1L - a2L * a2L
        if r3_max <= 0:
            return sym_phi_lower(a1_b, a2_b, u_val, arb(0))
        r3_a = arb_q(r3_max)
        # Choose grid up to w_max = min(2, 5*sqrt(r3_max))
        M = 60
        w_max = arb(1)
        m_vals = []
        ws = [w_max * arb(k) / arb(M) for k in range(M + 1)]
        for k in range(M):
            wb = ws[k].union(ws[k + 1])
            mk = sym_phi_lower(a1_b, a2_b, u_val, wb)
            m_vals.append(mk)
        # Running minimum M_k (decreasing)
        M_seq = []
        cur = m_vals[0]
        for mk in m_vals:
            if mk < cur:
                cur = mk
            M_seq.append(cur)
        M_seq.append(arb(0))
        lb = arb(0)
        for k in range(M):
            diff = M_seq[k] - M_seq[k + 1]
            if diff > arb(0):
                w_edge = ws[k + 1]
                tail_p = (arb(2) * (-arb_q(Fraction(3, 2)) * w_edge * w_edge / r3_a).exp()).upper()
                if tail_p > arb(1):
                    tail_p = arb(1)
                lb += diff * (arb(1) - tail_p)
        return lb.lower()

    def certify_2d_box_fourier(a1L, a1R, a2L, a2R, u_val):
        """
        Rigorous 2-factor Fourier lower bound on [a1L, a1R] x [a2L, a2R].
        Requires r3_min = 1 - a1R^2 - a2R^2 > 0? Wait: even if r3_min = 0,
        we only need r3_max = 1 - a1L^2 - a2L^2 > 0 and b_eff = min(a2R, sqrt(r3_max))!
        CHECK!! On [0, pi / b_eff]:
        - For ANY (a1, a2) in the box, r3^2 = 1 - a1^2 - a2^2 <= r3_max and a_j <= a2 <= a2R and a_j <= sqrt(r3^2) <= sqrt(r3_max),
          so a_j <= b_eff for ALL j >= 3!
        - L(r3^2, b_eff; s) >= L(r3_max, b_eff; s) (even if r3^2 = 0, prod_{j>=3} = 1 >= L(r3_max, b_eff; s)!!).
        - exp(-r3^2 s^2/6) <= exp(-max(0, r3_min) * s^2 / 6) <= 1!
        - For tail s >= pi / b_eff: |prod_{j>=3} sinc(a_j s)| <= 1 ALWAYS!
          Wait: if r3_min > 0 we can use D(r3_min, b_eff; s), otherwise just <= 1 (since |sinc(a1 s) sinc(a2 s)| <= 1/(a1 a2 s^2) ALREADY decays as s^{-2}!!).
        """
        a1_b = arb_interval(a1L, a1R)
        a2_b = arb_interval(a2L, a2R)
        r3_max = Fraction(1, 1) - a1L * a1L - a2L * a2L
        r3_min = max(Fraction(0, 1), Fraction(1, 1) - a1R * a1R - a2R * a2R)
        # Rational upper bound on b_eff <= min(a2R, sqrt(r3_max)):
        # Just take b_eff = a2R if a2R^2 <= r3_max, else rational upper bound on sqrt(r3_max)
        if a2R * a2R <= r3_max:
            b_eff = a2R
        else:
            # Find tight rational b_eff >= sqrt(r3_max) using integer sqrt
            num = r3_max.numerator * 1000000
            den = r3_max.denominator
            # ceil(sqrt(num/den)) / 1000
            q_int = (num + den - 1) // den
            # Exact integer ceil(sqrt(q_int)) via Newton iteration
            x = 1
            while x * x < q_int:
                x *= 2
            while True:
                nx = (x + q_int // x) // 2
                if nx >= x:
                    break
                x = nx
            while x * x < q_int:
                x += 1
            b_eff = Fraction(x, 1000)
            if b_eff > a2R:
                b_eff = a2R
        # Ensure b_eff^2 >= r3_max? Wait: for L_tail_arb(r3_max, b_eff, s) we only need b_eff > 0;
        # if b_eff^2 > r3_max, m = 0 and rem = r3_max, so L = sinc(sqrt(r3_max) * s), which is valid on [0, pi/sqrt(r3_max)] >= [0, pi/b_eff]!
        s_c = pi_a / arb_q(b_eff)
        # Use S_max_2 = 50
        S2 = Fraction(50, 1)
        use_D = (r3_min > Fraction(1, 50)) and (arb_q(b_eff) * arb_q(S2) > arb(1) / c1_up)

        def H_sand(s_b):
            f_b = sinc_arb(a1_b * s_b) * sinc_arb(a2_b * s_b)
            L = L_tail_arb(r3_max, b_eff, s_b)
            U = U_gauss_arb(r3_min, s_b)
            return prod_sandwich_bounds(f_b, L, U)

        def f_tail(s_b):
            base = two_over_pi * abs((u_val * s_b).cos()) * abs(sinc_arb(a1_b * s_b)) * abs(sinc_arb(a2_b * s_b))
            if use_D:
                return base * D_tail_arb(r3_min, b_eff, c1_up, s_b)
            return base

        n_m2 = 900 if a1L < Fraction(55, 100) else 240
        Im = enclose_cos_weighted_lower(u_val, H_sand, arb(0), s_c, n_m2)
        T1 = enclose_integral_upper(f_tail, s_c, arb_q(S2), 260)
        # Tail on [S2, inf): |sinc(a1 s) sinc(a2 s)| <= 1/(a1L * a2L * s^2), |prod_{j>=3}| <= D_S2 (or 1)
        # int_{S2}^inf s^{-2} ds = 1/S2
        D_S2 = D_tail_arb(r3_min, b_eff, c1_up, arb_q(S2)) if use_D else arb(1)
        T2 = (two_over_pi / (arb_q(a1L) * arb_q(a2L) * arb_q(S2))) * D_S2
        return (Im - T1 - T2).lower()

    # Build 2D grid for Regime 1C-rem:
    # a1 in [3/5, 37/40] (step 1/40 = 0.025 -> 13 slabs), a2 in [b1, a1R] (step 1/40)
    # Use adaptive subdivision if a box fails at coarse level!
    def certify_box_1C(a1L, a1R, a2L, a2R, depth=0):
        # Prune infeasible: a1L^2 + a2L^2 > 1 or a2L > a1R
        if a1L * a1L + a2L * a2L > Fraction(1, 1) or a2L > a1R:
            return (0, arb(10))
        # Prune completely inside algebraic diamond 1C-alg:
        # a1 + a2 >= 11/10 AND a1 - a2 <= u*/2
        if (a1L + a2L >= Fraction(11, 10)) and (arb_q(a1R - a2L) <= u_star / arb(2)):
            return (0, arb(10))
        # Try Chernoff first if r3_max <= 1/8
        r3_max = Fraction(1, 1) - a1L * a1L - a2L * a2L
        if r3_max <= Fraction(1, 8):
            lb = certify_2d_box_chernoff(a1L, a1R, a2L, a2R, u_star, arb(1))
            if lb > arb(1):
                return (1, lb)
        # Try 2-factor Fourier if r3_max > 0
        if r3_max > 0:
            lb = certify_2d_box_fourier(a1L, a1R, a2L, a2R, u_star)
            if lb > arb(1):
                return (1, lb)
        # Subdivide!
        assert depth < 5, f"1C-rem failed to certify box [{a1L},{a1R}]x[{a2L},{a2R}]"
        a1M = (a1L + a1R) / 2
        a2M = (a2L + a2R) / 2
        cnt = 0
        min_lb = arb(10)
        for (xL, xR) in [(a1L, a1M), (a1M, a1R)]:
            for (yL, yR) in [(a2L, a2M), (a2M, a2R)]:
                c, l = certify_box_1C(xL, xR, yL, yR, depth + 1)
                cnt += c
                if l < min_lb:
                    min_lb = l
        return (cnt, min_lb)

    cnt_1C = 0
    min_LB_1C = arb(10)
    # Strip 1: a1 in [3/5, 17/20], a2 in [9/20, 17/20]
    for i in range(10):
        a1L = Fraction(60, 100) + Fraction(i, 40)
        a1R = a1L + Fraction(1, 40)
        for j in range(16):
            a2L = Fraction(45, 100) + Fraction(j, 40)
            a2R = a2L + Fraction(1, 40)
            c, l = certify_box_1C(a1L, a1R, a2L, a2R)
            cnt_1C += c
            if l < min_LB_1C:
                min_LB_1C = l
    # Strip 2: a1 in [17/20, 9/10], a2 in [7/20, 11/20] (since sqrt(1 - 0.85^2) = 0.5268 < 0.55)
    for i in range(2):
        a1L = Fraction(85, 100) + Fraction(i, 40)
        a1R = a1L + Fraction(1, 40)
        for j in range(8):
            a2L = Fraction(35, 100) + Fraction(j, 40)
            a2R = a2L + Fraction(1, 40)
            c, l = certify_box_1C(a1L, a1R, a2L, a2R)
            cnt_1C += c
            if l < min_LB_1C:
                min_LB_1C = l
    # Strip 3: a1 in [9/10, 37/40], a2 in [3/10, 9/20] (since sqrt(1 - 0.90^2) = 0.4359 < 0.45)
    a1L = Fraction(90, 100)
    a1R = Fraction(37, 40)
    for j in range(6):
        a2L = Fraction(30, 100) + Fraction(j, 40)
        a2R = a2L + Fraction(1, 40)
        c, l = certify_box_1C(a1L, a1R, a2L, a2R)
        cnt_1C += c
        if l < min_LB_1C:
            min_LB_1C = l
    assert min_LB_1C > arb(1), f"Regime 1C-rem failed: {min_LB_1C}"
    print(f"[PASS] Regime 1C-rem ({cnt_1C} certified boxes): min LB = {min_LB_1C.str(12)} > 1", flush=True)
    certs["T1_regime_1C_rem_boxes"] = cnt_1C
    certs["T1_regime_1C_rem_min_LB"] = min_LB_1C.str(12)

    # --- Regime 1D: Pure analytic Chernoff for a1 in [37/40, 1) ---
    # x = 1 - a1 in (0, 3/40]. A1 = 3*(37/40 - u*)^2 / 4, A2 = 3*(37/40 + u*)^2 / 4.
    # For all x in (0, 3/40], (exp(-A1/x) + exp(-A2/x))/x <= (exp(-A1/(3/40)) + exp(-A2/(3/40))) / (3/40) < 1!
    x_max = arb_q(Fraction(3, 40))
    a1_min_1D = arb_q(Fraction(37, 40))
    A1 = arb(3) * ((a1_min_1D - u_star) ** 2) / arb(4)
    A2 = arb(3) * ((a1_min_1D + u_star) ** 2) / arb(4)
    assert A1 > x_max and A2 > x_max
    ratio_1D = ((-A1 / x_max).exp() + (-A2 / x_max).exp()) / x_max
    assert ratio_1D < arb(1), f"Regime 1D failed: {ratio_1D}"
    print(f"[PASS] Regime 1D (a1 in [37/40, 1]): A1={A1.str(10)} > 3/40, max ratio = {ratio_1D.str(12)} < 1", flush=True)
    certs["T1_regime_1D_A1"] = A1.str(12)
    certs["T1_regime_1D_ratio"] = ratio_1D.str(12)

    # ================================================================
    # THEOREM 2: V_n(a, 1/2) > V_inf = sqrt(6/pi) * exp(-3/2)
    # ================================================================
    print("\n================ THEOREM 2 (u = 1, sharp Konig-Rudelson) ================", flush=True)

    # --- Regime 2A: Universal Edgeworth Kurtosis Regime, 0 < a1 <= 21/50 = 0.42 ---
    a0_2A = Fraction(21, 50)
    U_max = Fraction(5, 2)  # 2.5
    U_a = arb_q(U_max)
    C6 = -(sinc_arb(U_a).log() + U_a * U_a / arb(6) + (U_a ** 4) / arb(180)) / (U_a ** 6)
    C6_up = C6.upper()
    M4 = arb_q(Fraction(3, 10)) * V_inf

    # Cutoff s_cut_min = U_max / a0_2A = 6
    s_cut_2A = arb_q(U_max / a0_2A)
    # 1) Tail of M4 on [6, inf): (2/pi) int_6^inf e^{-s^2/6} (s^4/180) ds
    # Split [6, 20] by enclosure + analytic bound on [20, inf):
    # For s >= 20, s^4/180 * e^{-s^2/6} <= s * e^{-s^2/12} (since s^3/180 <= e^{s^2/12} at s=20: 8000/180 < 45 < e^{33}),
    # whose integral is 6 * e^{-400/12}!
    t_M4_a = enclose_integral_upper(lambda s: two_over_pi * (-s * s / arb(6)).exp() * (s ** 4) / arb(180), s_cut_2A, arb(20), 400)
    assert arb(20) ** 3 / arb(180) < (arb(400) / arb(12)).exp()
    t_M4_b = two_over_pi * arb(6) * (-arb(400) / arb(12)).exp()
    t_M4 = (t_M4_a + t_M4_b).upper()

    # 2) E_pos = (2/pi) int_0^inf max(0, cos(s)) e^{-s^2/6} C6 s^6 ds
    def f_Epos(s):
        c = s.cos()
        c_pos = arb(0).max(c.upper())
        return two_over_pi * c_pos * (-s * s / arb(6)).exp() * C6_up * (s ** 6)
    E_pos_a = enclose_integral_upper(f_Epos, arb(0), arb(20), 600)
    # On [20, inf): C6_up * s^6 * e^{-s^2/6} <= s * e^{-s^2/12} (check C6_up * 20^5 < e^{400/12})
    assert C6_up * (arb(20) ** 5) < (arb(400) / arb(12)).exp()
    E_pos = (E_pos_a + two_over_pi * arb(6) * (-arb(400) / arb(12)).exp()).upper()

    # 3) E_neg(a0) = (2/pi) int_0^inf max(0, -cos(s)) e^{-s^2/6} * (1/2) * (s^4/180 + C6*a0^2*s^6)^2 ds
    a0_sq = arb_q(a0_2A * a0_2A)
    def f_Eneg(s):
        c = (-s.cos())
        c_pos = arb(0).max(c.upper())
        poly = (s ** 4) / arb(180) + C6_up * a0_sq * (s ** 6)
        return two_over_pi * c_pos * (-s * s / arb(6)).exp() * (poly * poly) / arb(2)
    E_neg_a = enclose_integral_upper(f_Eneg, arb(0), arb(20), 600)
    # On [20, inf): (1/2)*(s^4/180 + C6_up*a0^2*s^6)^2 <= s * e^{s^2/12}
    poly20 = (arb(20) ** 4) / arb(180) + C6_up * a0_sq * (arb(20) ** 6)
    assert poly20 * poly20 / arb(2) < arb(20) * (arb(400) / arb(12)).exp()
    E_neg = (E_neg_a + two_over_pi * arb(6) * (-arb(400) / arb(12)).exp()).upper()

    # 4) Analytic monotone tail / a1^4 bound at a1 = a0 = 2/5:
    # Gaussian tail: (2/pi) * (1/a1^4) * int_{U_max/a1}^inf (1 + 1_{s>=pi/a1}) e^{-s^2/6} ds
    #   <= (2/pi) * (1/a1^4) * [ (3/(U_max/a1)) e^{-U_max^2/(6 a1^2)} + (3/(pi/a1)) e^{-pi^2/(6 a1^2)} ]
    #   Both terms strictly increasing in a1 on (0, 2/5] since U_max^2/(3*a1^2) > 3 and pi^2/(3*a1^2) > 3!
    a0_a = arb_q(a0_2A)
    assert U_a * U_a / (arb(3) * a0_sq) > arb(3)
    T_gauss_S4 = two_over_pi * (
        (arb(3) / (U_a * (a0_a ** 3))) * (-U_a * U_a / (arb(6) * a0_sq)).exp()
        + (arb(3) / (pi_a * (a0_a ** 3))) * (-pi_a * pi_a / (arb(6) * a0_sq)).exp()
    )
    # Sinc tail: (2/pi) * (1/a1^5) * [ (1/c1 - pi) c1^{1/a1^2} + c1^{1/a1^2 - 1} / (1/a1^2 - 1) ]
    # Strictly increasing in a1 on (0, 2/5] since 2*log(1/c1)/a0^2 > 5!
    p_2A = arb(1) / a0_sq
    assert arb(2) * (-c1_up.log()) / a0_sq > arb(5)
    T_sinc_S4 = two_over_pi * (a0_a ** (-5)) * (
        (arb(1) / c1_up - pi_a) * (c1_up ** p_2A)
        + (c1_up ** (p_2A - arb(1))) / (p_2A - arb(1))
    )
    c0_2A = (M4 - t_M4 - a0_sq * (E_pos + E_neg) - T_gauss_S4 - T_sinc_S4).lower()
    assert c0_2A > arb(0), f"Regime 2A failed: c0_2A = {c0_2A}"
    print(f"[PASS] Regime 2A (ALL 0 < a1 <= 21/50, ALL n): c0 >= {c0_2A.str(10)} > 0 (C6={C6_up.str(10)}, T_g={T_gauss_S4.str(8)}, T_s={T_sinc_S4.str(8)})", flush=True)
    certs["T2_regime_2A_C6"] = C6_up.str(12)
    certs["T2_regime_2A_c0"] = c0_2A.str(12)

    # --- Regime 2B: a1 in [21/50, 19/25] (0.42..0.76), a2 <= 9/20 = 0.45 ---
    # For a1 in [21/50, 9/20], a2 <= a1 <= aR <= 9/20 automatically; use b0 = aR.
    # For a1 in [9/20, 19/25], r2_min = 1 - (19/25)^2 = 264/625 = 0.4224 > (9/20)^2 = 0.2025; use b0 = 9/20.
    def eval_2B_interval(aL, aR, b0, n_m=300):
        r2_min = Fraction(1, 1) - aR * aR
        r2_max = Fraction(1, 1) - aL * aL
        assert b0 * b0 <= r2_min
        verify_analytic_tail_condition(r2_min, b0, c1_up, S_max)
        a_ball = arb_interval(aL, aR)
        s_c = pi_a / arb_q(b0)

        def H_sand(s_b):
            f_b = sinc_arb(a_ball * s_b)
            L = L_tail_arb(r2_max, b0, s_b)
            U = U_gauss_arb(r2_min, s_b)
            return prod_sandwich_bounds(f_b, L, U)

        def f_tail(s_b):
            return two_over_pi * abs(s_b.cos()) * abs(sinc_arb(a_ball * s_b)) * D_tail_arb(r2_min, b0, c1_up, s_b)

        Im = enclose_cos_weighted_lower(arb(1), H_sand, arb(0), s_c, n_m)
        T1 = enclose_integral_upper(f_tail, s_c, arb_q(S_max), 280)
        p_exp = arb_q(r2_min / (b0 * b0))
        T2 = (two_over_pi / arb_q(aL)) * ((arb_q(b0) * arb_q(S_max)) ** (-p_exp)) / p_exp
        return (Im - T1 - T2).lower()

    def certify_2B_rec(aL, aR, cap_b0, depth=0):
        b0 = aR if (cap_b0 and aR <= Fraction(9, 20)) else Fraction(9, 20)
        n_m = 4500 if aL < Fraction(46, 100) else (1500 if aL < Fraction(52, 100) else 400)
        lb = eval_2B_interval(aL, aR, b0, n_m=n_m)
        if lb > V_inf:
            return (1, lb, (str(aL), str(aR), str(b0)))
        assert depth < 5, f"Regime 2B failed on [{aL},{aR}] b0={b0}: lb={lb} vs Vinf={V_inf}"
        aM = (aL + aR) / 2
        c1_, l1_, w1_ = certify_2B_rec(aL, aM, cap_b0, depth + 1)
        c2_, l2_, w2_ = certify_2B_rec(aM, aR, cap_b0, depth + 1)
        if l1_ < l2_:
            return (c1_ + c2_, l1_, w1_)
        return (c1_ + c2_, l2_, w2_)

    cnt_2B = 0
    min_LB_2B = arb(10)
    worst_2B = None
    # [21/50, 9/20] in 3 initial slabs
    for k in range(3):
        aL = Fraction(42 + k, 100)
        aR = Fraction(43 + k, 100)
        c, l, w = certify_2B_rec(aL, aR, True)
        cnt_2B += c
        if l < min_LB_2B:
            min_LB_2B = l
            worst_2B = w
    # [9/20, 19/25] in 31 initial slabs
    for k in range(31):
        aL = Fraction(45 + k, 100)
        aR = Fraction(46 + k, 100)
        c, l, w = certify_2B_rec(aL, aR, False)
        cnt_2B += c
        if l < min_LB_2B:
            min_LB_2B = l
            worst_2B = w
    print(f"[PASS] Regime 2B ({cnt_2B} intervals): min LB = {min_LB_2B.str(12)} > V_inf (margin = {(min_LB_2B - V_inf).str(8)}) at {worst_2B}", flush=True)
    certs["T2_regime_2B_intervals"] = cnt_2B
    certs["T2_regime_2B_min_LB"] = min_LB_2B.str(12)

    # --- Regime 2C: 2D Box a1 in [9/20, 19/25], a2 in [9/20, min(a1, sqrt(1-a1^2))] ---
    def certify_box_2C(a1L, a1R, a2L, a2R, depth=0):
        if a1L * a1L + a2L * a2L > Fraction(1, 1) or a2L > a1R:
            return (0, arb(10))
        r3_max = Fraction(1, 1) - a1L * a1L - a2L * a2L
        if r3_max <= Fraction(1, 16):
            lb = certify_2d_box_chernoff(a1L, a1R, a2L, a2R, arb(1), V_inf)
            if lb > V_inf:
                return (1, lb)
        if r3_max > 0:
            lb = certify_2d_box_fourier(a1L, a1R, a2L, a2R, arb(1))
            if lb > V_inf:
                return (1, lb)
        assert depth < 5, f"2C failed on [{a1L},{a1R}]x[{a2L},{a2R}]"
        a1M = (a1L + a1R) / 2
        a2M = (a2L + a2R) / 2
        cnt = 0
        min_lb = arb(10)
        for (xL, xR) in [(a1L, a1M), (a1M, a1R)]:
            for (yL, yR) in [(a2L, a2M), (a2M, a2R)]:
                c, l = certify_box_2C(xL, xR, yL, yR, depth + 1)
                cnt += c
                if l < min_lb:
                    min_lb = l
        return (cnt, min_lb)

    cnt_2C = 0
    min_LB_2C = arb(10)
    # a1 in [45/100, 76/100] (step 1/50 -> 15 + 1 = 16 slabs, or step 1/40 on [45/100, 775/1000] clipped at 76/100)
    # Clean rational grid: a1 in [45/100..76/100] using 15 steps of 2/100 + [75/100, 76/100], a2 in [45/100..73/100] in 14 steps of 2/100
    a1_edges = [Fraction(45 + 2 * i, 100) for i in range(16)] + [Fraction(76, 100)]
    a2_edges = [Fraction(45 + 2 * j, 100) for j in range(15)]
    for i in range(len(a1_edges) - 1):
        a1L, a1R = a1_edges[i], a1_edges[i + 1]
        for j in range(len(a2_edges) - 1):
            a2L, a2R = a2_edges[j], a2_edges[j + 1]
            c, l = certify_box_2C(a1L, a1R, a2L, a2R)
            cnt_2C += c
            if l < min_LB_2C:
                min_LB_2C = l
    assert min_LB_2C > V_inf, f"Regime 2C failed: {min_LB_2C}"
    print(f"[PASS] Regime 2C ({cnt_2C} certified boxes): min LB = {min_LB_2C.str(12)} > V_inf (margin = {(min_LB_2C - V_inf).str(8)})", flush=True)
    certs["T2_regime_2C_boxes"] = cnt_2C
    certs["T2_regime_2C_min_LB"] = min_LB_2C.str(12)

    # --- Regime 2D: Pure analytic Ball (1986) + Chernoff for a1 in [19/25, 1) ---
    a1_2D = arb_q(Fraction(19, 25))
    # Verify derivative of (1/2 - sqrt((1-a)/(2(1+a))) - V_inf*a) is > 0 at a1 = 19/25 (hence on all [19/25, 1)):
    deriv_2D = arb(1) / ((arb(1) + a1_2D) * (arb(2) * (arb(1) - a1_2D * a1_2D)).sqrt()) - V_inf
    assert deriv_2D > arb(0)
    # Verify value at left endpoint a1 = 19/25:
    val_2D = (arb_q(Fraction(1, 2)) - ((arb(1) - a1_2D) / (arb(2) * (arb(1) + a1_2D))).sqrt()
              - (-arb_q(Fraction(3, 2)) * (arb(1) + a1_2D) / (arb(1) - a1_2D)).exp()) / a1_2D
    assert val_2D > V_inf
    print(f"[PASS] Regime 2D (a1 in [19/25, 1]): deriv >= {deriv_2D.str(10)} > 0, LB(19/25) = {val_2D.str(12)} > V_inf", flush=True)
    certs["T2_regime_2D_deriv"] = deriv_2D.str(12)
    certs["T2_regime_2D_LB"] = val_2D.str(12)

    # --- Theorem 3: Exact Edgeworth phase-transition threshold t_Edg = (1/2)*sqrt(1 - sqrt(2/3)) ---
    t_star = u_star / arb(2)
    t_edg = (arb(1) - arb_q(Fraction(2, 3)).sqrt()).sqrt() / arb(2)
    # Verify H_4(2*sqrt(3)*t_edg) = 144*t^4 - 72*t^2 + 3 contains 0, and t_star < t_edg < 1/2:
    H4_edg = arb(144) * (t_edg ** 4) - arb(72) * (t_edg ** 2) + arb(3)
    assert H4_edg.contains(arb(0))
    assert t_star < t_edg and t_edg < arb_q(Fraction(1, 2))
    # Verify improvement factor over Konig-Rudelson 1/17:
    kr_ratio = V_inf * arb(17)
    print(f"[PASS] Theorem 3: t* = {t_star.str(15)} < t_Edg = {t_edg.str(15)} < 1/2; 17*V_inf = {kr_ratio.str(10)}", flush=True)
    certs["t_star"] = t_star.str(18)
    certs["t_edg"] = t_edg.str(18)
    certs["kr_improvement_factor"] = kr_ratio.str(12)

    # Save certificates JSON
    out_path = Path(__file__).parent / "certificates.json"
    out_path.write_text(json.dumps(certs, indent=2) + "\n", encoding="utf-8")
    print("\nALL ZERO-FLOAT FLINT-ARB CERTIFICATIONS PASSED!", flush=True)


if __name__ == "__main__":
    main()
