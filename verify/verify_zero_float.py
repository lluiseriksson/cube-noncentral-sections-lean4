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
    """Certified arb ball enclosing [lo, hi] where lo <= hi are arb, Fraction, or int."""
    a = lo if isinstance(lo, arb) else arb_q(lo)
    b = hi if isinstance(hi, arb) else arb_q(hi)
    return a.union(b)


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
    part1 = _sinc_point(pi_val).union(_sinc_point(u_lo))
    part2 = (pi_val.union(u_hi)).sin() / (pi_val.union(u_hi))
    return part1.union(part2)


def sinc_abs_bound_ge_pi():
    """
    Rigorous enclosure of c1 = max_{u >= pi} |sinc(u)| = 1/sqrt(1 + u1^2),
    where u1 in (pi, 3*pi/2) is the unique root of tan(u) = u.
    """
    u_lo = arb_q(Fraction(4493409, 1000000))
    u_hi = arb_q(Fraction(4493410, 1000000))
    pi_val = arb.pi()
    assert u_lo > pi_val and u_hi < arb(3) * pi_val / arb(2)
    f_lo = u_lo.sin() - u_lo * u_lo.cos()
    f_hi = u_hi.sin() - u_hi * u_hi.cos()
    assert f_lo > arb(0) and f_hi < arb(0), "Failed to bracket u1!"
    u1_ball = u_lo.union(u_hi)
    c1_ball = arb(1) / (arb(1) + u1_ball * u1_ball).sqrt()
    assert arb(1) / (arb(2) * pi_val) < c1_ball
    return u1_ball, c1_ball


def L_tail_arb(r2_max, b0, s_ball):
    """
    Rigorous lower bound for L(r^2, b0; s) over 0 <= r^2 <= r2_max and s in s_ball subset [0, pi/b0].
    Valid for ALL r2_max >= 0 and ALL b0 > 0 (extended Lemma 2.2).
    """
    assert isinstance(r2_max, Fraction) and isinstance(b0, Fraction)
    if r2_max == 0:
        return arb(1)
    b0_sq = b0 * b0
    m = int(r2_max // b0_sq)
    rem = r2_max - m * b0_sq
    b0_a = arb_q(b0)
    res = sinc_arb(b0_a * s_ball) ** m if m > 0 else arb(1)
    if rem > 0:
        rem_sqrt = arb_q(rem).sqrt()
        res = res * sinc_arb(rem_sqrt * s_ball)
    if res.lower() < arb(0):
        res = arb(0).union(res.upper())
    return res


def U_gauss_arb(r2_min, s_ball):
    """Rigorous upper bound for exp(-r^2 * s^2 / 6) over r^2 >= r2_min >= 0."""
    return (-arb_q(r2_min) * s_ball * s_ball / arb(6)).exp()


def D_tail_arb(r2_min, b0, c1_up, s_ball):
    """
    Rigorous upper bound for D(r^2, b0; s) over r^2 >= r2_min > 0 and s in s_ball >= pi/b0.
    """
    assert r2_min > 0
    r2_a = arb_q(r2_min)
    b0_a = arb_q(b0)
    p = r2_a / (b0_a * b0_a)
    g = (-r2_a * s_ball * s_ball / arb(6)).exp()
    inv_bs = arb(1) / (b0_a * s_ball)
    base_up = c1_up.min(inv_bs.upper())
    h = base_up ** p
    return g.upper().max(h.upper())


def enclose_integral_lower(func_ball, a_end, b_end, n_panels):
    """Certified lower bound for int_{a_end}^{b_end} f(s) ds via Arb interval enclosure."""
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
    """Certified upper bound for int_{a_end}^{b_end} f(s) ds via Arb interval enclosure."""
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
    by splitting at exact zeros (2j+1)*pi/(2*u_val) and integrating cos(u_val*s)
    analytically on each panel [s_k, s_{k+1}].
    """
    pi_a = arb.pi()
    two_over_pi = arb(2) / pi_a
    a_a = a_end if isinstance(a_end, arb) else arb_q(a_end)
    b_a = b_end if isinstance(b_end, arb) else arb_q(b_end)
    if not (b_a > a_a):
        return arb(0)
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
    n_segs = max(1, len(breaks) - 1)
    n_seg = max(30, n_panels // n_segs)
    for idx in range(len(breaks) - 1):
        seg_a = breaks[idx]
        seg_b = breaks[idx + 1]
        mid = (seg_a + seg_b) / arb(2)
        c_mid = (u_val * mid).cos()
        is_pos = (c_mid > arb(0))
        assert is_pos or (c_mid < arb(0)), "Segment straddles cosine zero!"
        step = (seg_b - seg_a) / arb(n_seg)
        for k in range(n_seg):
            sk = seg_a + arb(k) * step
            sk1 = seg_a + arb(k + 1) * step if k + 1 < n_seg else seg_b
            s_ball = sk.union(sk1)
            cos_int = ((u_val * sk1).sin() - (u_val * sk).sin()) / u_val
            H_lo, H_hi = H_sandwich_fn(s_ball)
            if is_pos:
                term = cos_int.lower() * H_lo if H_lo >= arb(0) else cos_int.upper() * H_lo
            else:
                term = cos_int.lower() * H_hi if H_hi >= arb(0) else cos_int.upper() * H_hi
            total += term
    return (two_over_pi * total).lower()


def prod_sandwich_bounds(f_ball, L_ball, U_ball):
    """
    Given arb enclosure f_ball of f(s) and 0 <= L_ball <= phi(s) <= U_ball,
    return (lo, hi) such that lo <= f(s)*phi(s) <= hi.
    """
    f_lo = f_ball.lower()
    f_hi = f_ball.upper()
    L_lo = L_ball.lower()
    U_hi = U_ball.upper()
    lo = f_lo * L_lo if f_lo >= arb(0) else f_lo * U_hi
    hi = f_hi * U_hi if f_hi >= arb(0) else f_hi * L_lo
    return lo.lower(), hi.upper()


def sandwich_term_lower(g_ball, L_ball, U_ball):
    """Rigorous lower bound on g(s)*phi(s) for 0 <= L_ball <= phi(s) <= U_ball."""
    g_lo = g_ball.lower()
    if g_lo >= arb(0):
        return g_lo * L_ball.lower()
    return g_lo * U_ball.upper()


def verify_analytic_tail_condition(b0, c1_up, S_max):
    """Verify b0 * S_max > max(1/c1, 3) and (b0*S_max)^2/6 > log(b0*S_max)."""
    x = arb_q(b0) * arb_q(S_max)
    assert x > arb(1) / c1_up, f"Need b0*S_max > 1/c1, got {x}"
    assert x > arb(3), f"Need b0*S_max > 3, got {x}"
    assert (x * x) / arb(6) > x.log()


def ceil_sqrt_rat_milli(q):
    """Exact rational ceiling ceil(1000 * sqrt(q)) / 1000 for Fraction q > 0 using integer Newton."""
    assert isinstance(q, Fraction) and q > 0
    num = q.numerator * 1000000
    den = q.denominator
    q_int = (num + den - 1) // den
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
    res = Fraction(x, 1000)
    assert res * res >= q
    return res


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
    box_certs = {"T1_1B": [], "T1_1C_rem": [], "T2_2B": [], "T2_2C": []}

    # ================================================================
    # THEOREM 1: V_n(a, t*) >= 1 for u* = sqrt(2) - 1
    # ================================================================
    print("\n================ THEOREM 1 (u* = sqrt(2) - 1) ================", flush=True)

    # --- Regime 1A: a1 <= 3/5 = 0.60 ---
    a0 = Fraction(3, 5)
    s_cut = pi_a / arb_q(a0)
    S_max = Fraction(60, 1)
    verify_analytic_tail_condition(a0, c1_up, S_max)

    def f_1A_main(s_b):
        g = two_over_pi * (u_star * s_b).cos()
        L = L_tail_arb(Fraction(1, 1), a0, s_b)
        U = U_gauss_arb(Fraction(1, 1), s_b)
        return sandwich_term_lower(g, L, U)

    def f_1A_tail(s_b):
        return two_over_pi * abs((u_star * s_b).cos()) * D_tail_arb(Fraction(1, 1), a0, c1_up, s_b)

    I_1A = enclose_integral_lower(f_1A_main, arb(0), s_cut, 600)
    T1_1A = enclose_integral_upper(f_1A_tail, s_cut, arb_q(S_max), 800)
    p_1A = arb_q(Fraction(1, 1) / (a0 * a0))
    T2_1A = two_over_pi * ((arb_q(a0) * arb_q(S_max)) ** (-p_1A)) * arb_q(S_max) / (p_1A - arb(1))
    LB_1A = (I_1A - T1_1A - T2_1A).lower()
    assert LB_1A > arb(1), f"Regime 1A failed: {LB_1A}"
    print(f"[PASS] Regime 1A (a1 <= 3/5): LB = {LB_1A.str(12)} > 1 (margin = {(LB_1A - arb(1)).str(8)})", flush=True)
    certs["T1_regime_1A_LB"] = LB_1A.str(12)

    # --- Regime 1B: a1 in [3/5, 37/40] with a2 <= b1(a1) ---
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
        assert b0 * b0 <= r2_min
        verify_analytic_tail_condition(b0, c1_up, S_max)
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
        T2 = (two_over_pi / arb_q(aL)) * ((arb_q(b0) * arb_q(S_max)) ** (-p_exp)) / p_exp
        lb = (Im - T1 - T2).lower()
        assert lb > arb(1), f"Regime 1B failed on [{aL}, {aR}] b0={b0}: lb={lb}"
        box_certs["T1_1B"].append([str(aL), str(aR), str(b0), lb.str(10)])
        if lb < min_LB_1B:
            min_LB_1B = lb
            worst_1B = [str(aL), str(aR), str(b0)]
    print(f"[PASS] Regime 1B ({len(sub_1B)} intervals): min LB = {min_LB_1B.str(12)} > 1 at {worst_1B}", flush=True)
    certs["T1_regime_1B_intervals"] = len(sub_1B)
    certs["T1_regime_1B_min_LB"] = min_LB_1B.str(12)
    certs["T1_regime_1B_worst"] = worst_1B

    # --- Regime 1C-alg: Exact algebraic diamond a1+a2 >= 11/10 and a1-a2 <= u*/2 ---
    s0_alg = (arb(1) + arb(12) * u_star * u_star) / (arb(2).sqrt() * (arb(6) * u_star - arb_q(Fraction(1, 2))))
    assert s0_alg < arb_q(Fraction(11, 10))
    print(f"[PASS] Regime 1C-alg: exact root s0 = {s0_alg.str(12)} < 11/10 = 1.1", flush=True)
    certs["T1_regime_1C_alg_s0"] = s0_alg.str(15)

    # --- Helper functions for 2D box certification (Regimes 1C-rem and 2C) ---
    def f2_Z_arb_lower(a1_b, a2_b, x_b):
        """
        Rigorous nonnegative lower bound for 2*f_Z(x) = min(1/a1, max(0, (a1+a2-|x|)/(2*a1*a2))).
        Explicitly clamped below by 0.
        """
        ax = abs(x_b)
        v1 = (arb(1) / a1_b).lower()
        v2 = ((a1_b + a2_b - ax) / (arb(2) * a1_b * a2_b)).lower()
        if v2 < arb(0):
            v2 = arb(0)
        res = v1.min(v2)
        if res < arb(0):
            res = arb(0)
        return res

    def sym_phi_lower(a1_b, a2_b, u_val, w_b):
        val = (f2_Z_arb_lower(a1_b, a2_b, u_val + w_b) + f2_Z_arb_lower(a1_b, a2_b, u_val - w_b)) / arb(2)
        if val < arb(0):
            val = arb(0)
        return val

    def certify_2d_box_chernoff(a1L, a1R, a2L, a2R, u_val):
        """
        Rigorous lower bound on E[sym_phi(|W|)] via nonnegative clamped layer-cake + Chernoff:
        m_k = max(0, lower(sym_phi([w_k, w_{k+1}]))), M_k = min_{0 <= j <= k} m_j >= 0, M_60 = 0.
        """
        a1_b = arb_interval(a1L, a1R)
        a2_b = arb_interval(a2L, a2R)
        r3_max = Fraction(1, 1) - a1L * a1L - a2L * a2L
        if r3_max <= 0:
            return sym_phi_lower(a1_b, a2_b, u_val, arb(0))
        r3_a = arb_q(r3_max)
        M = 60
        w_max = arb(1)
        ws = [w_max * arb(k) / arb(M) for k in range(M + 1)]
        m_vals = []
        for k in range(M):
            wb = ws[k].union(ws[k + 1])
            mk = sym_phi_lower(a1_b, a2_b, u_val, wb)
            assert mk >= arb(0)
            m_vals.append(mk)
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
            assert diff >= arb(0)
            if diff > arb(0):
                w_edge = ws[k + 1]
                tail_p = (arb(2) * (-arb_q(Fraction(3, 2)) * w_edge * w_edge / r3_a).exp()).upper()
                if tail_p > arb(1):
                    tail_p = arb(1)
                lb += diff * (arb(1) - tail_p)
        return lb.lower()

    def certify_2d_box_fourier(a1L, a1R, a2L, a2R, u_val, n_m2=None):
        """
        Rigorous two-factor Fourier lower bound on [a1L, a1R] x [a2L, a2R].
        Requires r3_max = 1 - a1L^2 - a2L^2 > 0.
        Deterministically selects b_eff = min(a2R, ceil_sqrt_rat_milli(r3_max)) and asserts pi/b_eff < S2 = 50.
        Tail mode:
          - Case (a) r3_min > 1/50 and b_eff*S2 > 1/c1: Lemma 2.3 Holder dominant D(r3_min, b_eff; s) on [pi/b_eff, S2]
            and closed-form (2/(pi*a1L*a2L*S2))*D(r3_min, b_eff; S2) on [S2, inf).
          - Case (b) r3_min <= 1/50 (including r3_min = 0): trivial bound |prod_{j>=3} sinc| <= 1 on [pi/b_eff, inf),
            giving integral of base on [pi/b_eff, S2] plus closed-form 2/(pi*a1L*a2L*S2) on [S2, inf).
        """
        a1_b = arb_interval(a1L, a1R)
        a2_b = arb_interval(a2L, a2R)
        r3_max = Fraction(1, 1) - a1L * a1L - a2L * a2L
        assert r3_max > 0
        r3_min = max(Fraction(0, 1), Fraction(1, 1) - a1R * a1R - a2R * a2R)
        if a2R * a2R <= r3_max:
            b_eff = a2R
        else:
            b_eff = min(a2R, ceil_sqrt_rat_milli(r3_max))
        s_c = pi_a / arb_q(b_eff)
        S2 = Fraction(50, 1)
        assert s_c < arb_q(S2), f"pi/b_eff = {s_c} >= S2 = {S2}"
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

        if n_m2 is None:
            n_m2 = 1200 if a1L < Fraction(55, 100) else 320
        Im = enclose_cos_weighted_lower(u_val, H_sand, arb(0), s_c, n_m2)
        T1 = enclose_integral_upper(f_tail, s_c, arb_q(S2), 260)
        D_S2 = D_tail_arb(r3_min, b_eff, c1_up, arb_q(S2)) if use_D else arb(1)
        T2 = (two_over_pi / (arb_q(a1L) * arb_q(a2L) * arb_q(S2))) * D_S2
        mode = "fourier_D" if use_D else "fourier_1"
        return (Im - T1 - T2).lower(), mode, b_eff

    # --- Regime 1C-rem: require strong safety margin LB > 1 + 1/1000 ---
    target_1C = arb(1) + arb_q(Fraction(1, 1000))

    def certify_box_1C(a1L, a1R, a2L, a2R, depth=0):
        if a1L * a1L + a2L * a2L > Fraction(1, 1) or a2L > a1R:
            return (0, arb(10), None)
        if (a1L + a2L >= Fraction(11, 10)) and (arb_q(a1R - a2L) <= u_star / arb(2)):
            return (0, arb(10), None)
        r3_max = Fraction(1, 1) - a1L * a1L - a2L * a2L
        # Deterministic dispatch: try Chernoff first whenever r3_max <= 1/8
        if r3_max <= Fraction(1, 8):
            lb = certify_2d_box_chernoff(a1L, a1R, a2L, a2R, u_star)
            if lb > target_1C:
                box_certs["T1_1C_rem"].append([str(a1L), str(a1R), str(a2L), str(a2R), "chernoff", lb.str(10)])
                return (1, lb, [str(a1L), str(a1R), str(a2L), str(a2R), "chernoff"])
        # Only call Fourier when r3_max > 1/100 (guarantees b_eff >= 1/10 => pi/b_eff <= 10*pi < 50 and b_eff*50 >= 5 > 1/c1)
        if r3_max > Fraction(1, 100):
            lb, mode, _ = certify_2d_box_fourier(a1L, a1R, a2L, a2R, u_star)
            if lb > target_1C:
                box_certs["T1_1C_rem"].append([str(a1L), str(a1R), str(a2L), str(a2R), mode, lb.str(10)])
                return (1, lb, [str(a1L), str(a1R), str(a2L), str(a2R), mode])
        assert depth < 5, f"1C-rem failed on [{a1L},{a1R}]x[{a2L},{a2R}]"
        a1M = (a1L + a1R) / 2
        a2M = (a2L + a2R) / 2
        cnt = 0
        min_lb = arb(10)
        worst = None
        for (xL, xR) in [(a1L, a1M), (a1M, a1R)]:
            for (yL, yR) in [(a2L, a2M), (a2M, a2R)]:
                c, l, w = certify_box_1C(xL, xR, yL, yR, depth + 1)
                cnt += c
                if l < min_lb:
                    min_lb = l
                    worst = w
        return (cnt, min_lb, worst)

    cnt_1C = 0
    min_LB_1C = arb(10)
    worst_1C = None
    for i in range(10):
        a1L = Fraction(60, 100) + Fraction(i, 40)
        a1R = a1L + Fraction(1, 40)
        for j in range(16):
            a2L = Fraction(45, 100) + Fraction(j, 40)
            a2R = a2L + Fraction(1, 40)
            c, l, w = certify_box_1C(a1L, a1R, a2L, a2R)
            cnt_1C += c
            if l < min_LB_1C:
                min_LB_1C = l
                worst_1C = w
    for i in range(2):
        a1L = Fraction(85, 100) + Fraction(i, 40)
        a1R = a1L + Fraction(1, 40)
        for j in range(8):
            a2L = Fraction(35, 100) + Fraction(j, 40)
            a2R = a2L + Fraction(1, 40)
            c, l, w = certify_box_1C(a1L, a1R, a2L, a2R)
            cnt_1C += c
            if l < min_LB_1C:
                min_LB_1C = l
                worst_1C = w
    a1L = Fraction(90, 100)
    a1R = Fraction(37, 40)
    for j in range(6):
        a2L = Fraction(30, 100) + Fraction(j, 40)
        a2R = a2L + Fraction(1, 40)
        c, l, w = certify_box_1C(a1L, a1R, a2L, a2R)
        cnt_1C += c
        if l < min_LB_1C:
            min_LB_1C = l
            worst_1C = w
    assert min_LB_1C > target_1C
    print(f"[PASS] Regime 1C-rem ({cnt_1C} boxes): min LB = {min_LB_1C.str(12)} > 1.001 at {worst_1C}", flush=True)
    certs["T1_regime_1C_rem_boxes"] = cnt_1C
    certs["T1_regime_1C_rem_min_LB"] = min_LB_1C.str(12)
    certs["T1_regime_1C_rem_worst"] = worst_1C

    # --- Regime 1D: Pure analytic Chernoff for a1 in [37/40, 1) ---
    x_max = arb_q(Fraction(3, 40))
    a1_min_1D = arb_q(Fraction(37, 40))
    A1 = arb(3) * ((a1_min_1D - u_star) ** 2) / arb(4)
    A2 = arb(3) * ((a1_min_1D + u_star) ** 2) / arb(4)
    assert A1 > x_max and A2 > x_max
    ratio_1D = ((-A1 / x_max).exp() + (-A2 / x_max).exp()) / x_max
    assert ratio_1D < arb(1)
    print(f"[PASS] Regime 1D (a1 in [37/40, 1]): A1={A1.str(10)} > 3/40, ratio = {ratio_1D.str(12)} < 1", flush=True)
    certs["T1_regime_1D_A1"] = A1.str(12)
    certs["T1_regime_1D_ratio"] = ratio_1D.str(12)

    # ================================================================
    # THEOREM 2 & THEOREM 3: V_n(a, 1/2) > V_inf & Non-Asymptotic Edgeworth
    # ================================================================
    print("\n================ THEOREM 2 & 3 (u = 1, sharp Konig-Rudelson) ================", flush=True)

    # --- Regime 2A: Universal Edgeworth Kurtosis Regime, 0 < a1 <= 21/50 = 0.42 ---
    a0_2A = Fraction(21, 50)
    U_max = Fraction(5, 2)
    U_a = arb_q(U_max)
    C6 = -(sinc_arb(U_a).log() + U_a * U_a / arb(6) + (U_a ** 4) / arb(180)) / (U_a ** 6)
    C6_up = C6.upper()
    M4 = arb_q(Fraction(3, 10)) * V_inf

    s_cut_2A = arb_q(U_max / a0_2A)
    # Tight 2400-panel enclosures on [0, 20] + analytic tail on [20, inf)
    t_M4_a = enclose_integral_upper(lambda s: two_over_pi * (-s * s / arb(6)).exp() * (s ** 4) / arb(180), s_cut_2A, arb(20), 1200)
    assert arb(20) ** 3 / arb(180) < (arb(400) / arb(12)).exp()
    t_M4_b = two_over_pi * arb(6) * (-arb(400) / arb(12)).exp()
    t_M4 = (t_M4_a + t_M4_b).upper()

    def f_Epos(s):
        c = s.cos()
        c_pos = arb(0).max(c.upper())
        return two_over_pi * c_pos * (-s * s / arb(6)).exp() * C6_up * (s ** 6)
    E_pos_a = enclose_integral_upper(f_Epos, arb(0), arb(20), 2400)
    assert C6_up * (arb(20) ** 5) < (arb(400) / arb(12)).exp()
    E_pos = (E_pos_a + two_over_pi * arb(6) * (-arb(400) / arb(12)).exp()).upper()

    a0_sq = arb_q(a0_2A * a0_2A)
    def f_Eneg(s):
        c = (-s.cos())
        c_pos = arb(0).max(c.upper())
        poly = (s ** 4) / arb(180) + C6_up * a0_sq * (s ** 6)
        return two_over_pi * c_pos * (-s * s / arb(6)).exp() * (poly * poly) / arb(2)
    E_neg_a = enclose_integral_upper(f_Eneg, arb(0), arb(20), 2400)
    poly20 = (arb(20) ** 4) / arb(180) + C6_up * a0_sq * (arb(20) ** 6)
    assert poly20 * poly20 / arb(2) < arb(20) * (arb(400) / arb(12)).exp()
    E_neg = (E_neg_a + two_over_pi * arb(6) * (-arb(400) / arb(12)).exp()).upper()

    # Also compute full unsigned E_tot for uniform two-sided Theorem 1.3(1):
    # E_tot = (2/pi) int_0^inf e^{-s^2/6} [ C6*s^6 + (1/2)*(s^4/180 + C6*a0^2*s^6)^2 ] ds
    def f_Etot(s):
        poly = (s ** 4) / arb(180) + C6_up * a0_sq * (s ** 6)
        return two_over_pi * (-s * s / arb(6)).exp() * (C6_up * (s ** 6) + (poly * poly) / arb(2))
    E_tot_a = enclose_integral_upper(f_Etot, arb(0), arb(20), 1600)
    assert (C6_up * (arb(20) ** 6) + poly20 * poly20 / arb(2)) < arb(20) * (arb(400) / arb(12)).exp()
    E_tot = (E_tot_a + two_over_pi * arb(6) * (-arb(400) / arb(12)).exp()).upper()

    a0_a = arb_q(a0_2A)
    # Verify monotonicity of both Regime 2A (divide by a1^4) and Theorem 1.3(1) (divide by a1^2 * a1^4)
    assert U_a * U_a / (arb(3) * a0_sq) > arb(7)
    T_gauss_S4 = two_over_pi * (
        (arb(3) / (U_a * (a0_a ** 3))) * (-U_a * U_a / (arb(6) * a0_sq)).exp()
        + (arb(3) / (pi_a * (a0_a ** 3))) * (-pi_a * pi_a / (arb(6) * a0_sq)).exp()
    )
    p_2A = arb(1) / a0_sq
    assert arb(2) * (-c1_up.log()) / a0_sq > arb(7)
    T_sinc_S4 = two_over_pi * (a0_a ** (-5)) * (
        (arb(1) / c1_up - pi_a) * (c1_up ** p_2A)
        + (c1_up ** (p_2A - arb(1))) / (p_2A - arb(1))
    )
    a0_sq_E = (a0_sq * (E_pos + E_neg)).upper()
    c0_2A = (M4 - t_M4 - a0_sq_E - T_gauss_S4 - T_sinc_S4).lower()
    assert c0_2A > arb(0), f"Regime 2A failed: c0_2A = {c0_2A}"

    # Explicit universal constant K for uniform two-sided Theorem 1.3(1):
    # |V_n(a, t) - V_inf(t) + (1/20)*H_4(2*sqrt(3)*t)*V_inf(t)*S_4| <= K * a1^2 * S_4 for ALL t in R, ALL a1 <= 21/50!
    # Check monotonicity of t_M4(a1)/a1^2: using analytic Mills upper bound on int_B^inf s^4 e^{-s^2/6} ds = (3 B^3 + 9 B) e^{-B^2/6} + 9 int_B^inf e^{-s^2/6} ds
    # <= (3 B^3 + 9 B + 27/B) e^{-B^2/6} where B = U_max / a1!
    # Dividing by a1^2 gives terms proportional to a1^{-5}, a1^{-3}, a1^{-1} times e^{-U_max^2/(6 a1^2)},
    # ALL strictly increasing on (0, a0] since U_max^2 / (3 a0^2) > 11.8 > 5!
    B_0 = U_a / a0_a
    t_M4_mills = (two_over_pi / arb(180)) * (arb(3) * (B_0 ** 3) + arb(9) * B_0 + arb(27) / B_0) * (-B_0 * B_0 / arb(6)).exp()
    K_edg = (E_tot + (t_M4_mills + T_gauss_S4 + T_sinc_S4) / a0_sq).upper()

    print(
        f"[PASS] Regime 2A (ALL 0 < a1 <= 21/50): M4={M4.str(8)}, t_M4={t_M4.str(8)}, "
        f"E+={E_pos.str(8)}, E-={E_neg.str(8)}, a0^2(E+E-)={a0_sq_E.str(8)}, "
        f"T_g={T_gauss_S4.str(8)}, T_s={T_sinc_S4.str(8)} => c0 >= {c0_2A.str(10)} > 0",
        flush=True,
    )
    print(f"[PASS] Theorem 3(1) uniform two-sided constant: K <= {K_edg.str(10)} (E_tot={E_tot.str(8)})", flush=True)
    certs["T2_regime_2A_C6"] = C6_up.str(12)
    certs["T2_regime_2A_M4"] = M4.str(12)
    certs["T2_regime_2A_tM4"] = t_M4.str(12)
    certs["T2_regime_2A_Epos"] = E_pos.str(12)
    certs["T2_regime_2A_Eneg"] = E_neg.str(12)
    certs["T2_regime_2A_a0sqE"] = a0_sq_E.str(12)
    certs["T2_regime_2A_Tg"] = T_gauss_S4.str(12)
    certs["T2_regime_2A_Ts"] = T_sinc_S4.str(12)
    certs["T2_regime_2A_c0"] = c0_2A.str(12)
    certs["T3_uniform_K"] = K_edg.str(12)

    # --- Regime 2B: a1 in [21/50, 19/25], a2 <= 9/20, require strong margin > V_inf + 1/5000 ---
    target_2B = V_inf + arb_q(Fraction(1, 5000))

    def eval_2B_interval(aL, aR, b0, n_m=300):
        r2_min = Fraction(1, 1) - aR * aR
        r2_max = Fraction(1, 1) - aL * aL
        assert b0 * b0 <= r2_min
        verify_analytic_tail_condition(b0, c1_up, S_max)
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
        n_m = 6000 if aL < Fraction(46, 100) else (1800 if aL < Fraction(52, 100) else 450)
        lb = eval_2B_interval(aL, aR, b0, n_m=n_m)
        if lb > target_2B:
            box_certs["T2_2B"].append([str(aL), str(aR), str(b0), lb.str(10)])
            return (1, lb, [str(aL), str(aR), str(b0)])
        assert depth < 6, f"Regime 2B failed on [{aL},{aR}] b0={b0}: lb={lb} vs target={target_2B}"
        aM = (aL + aR) / 2
        c1_, l1_, w1_ = certify_2B_rec(aL, aM, cap_b0, depth + 1)
        c2_, l2_, w2_ = certify_2B_rec(aM, aR, cap_b0, depth + 1)
        if l1_ < l2_:
            return (c1_ + c2_, l1_, w1_)
        return (c1_ + c2_, l2_, w2_)

    cnt_2B = 0
    min_LB_2B = arb(10)
    worst_2B = None
    for k in range(3):
        aL = Fraction(42 + k, 100)
        aR = Fraction(43 + k, 100)
        c, l, w = certify_2B_rec(aL, aR, True)
        cnt_2B += c
        if l < min_LB_2B:
            min_LB_2B = l
            worst_2B = w
    for k in range(31):
        aL = Fraction(45 + k, 100)
        aR = Fraction(46 + k, 100)
        c, l, w = certify_2B_rec(aL, aR, False)
        cnt_2B += c
        if l < min_LB_2B:
            min_LB_2B = l
            worst_2B = w
    assert min_LB_2B > target_2B
    print(f"[PASS] Regime 2B ({cnt_2B} intervals): min LB = {min_LB_2B.str(12)} (margin = {(min_LB_2B - V_inf).str(8)}) at {worst_2B}", flush=True)
    certs["T2_regime_2B_intervals"] = cnt_2B
    certs["T2_regime_2B_min_LB"] = min_LB_2B.str(12)
    certs["T2_regime_2B_worst"] = worst_2B

    # --- Regime 2C: 2D Box a1 in [9/20, 19/25], a2 in [9/20, min(a1, sqrt(1-a1^2))], require margin > 1/2000 (5e-4) ---
    target_2C = V_inf + arb_q(Fraction(1, 2000))

    def certify_box_2C(a1L, a1R, a2L, a2R, depth=0):
        if a1L * a1L + a2L * a2L > Fraction(1, 1) or a2L > a1R:
            return (0, arb(10), None)
        r3_max = Fraction(1, 1) - a1L * a1L - a2L * a2L
        if r3_max <= Fraction(1, 16):
            lb = certify_2d_box_chernoff(a1L, a1R, a2L, a2R, arb(1))
            if lb > target_2C:
                box_certs["T2_2C"].append([str(a1L), str(a1R), str(a2L), str(a2R), "chernoff", lb.str(10)])
                return (1, lb, [str(a1L), str(a1R), str(a2L), str(a2R), "chernoff"])
        if r3_max > Fraction(1, 100):
            n_m2 = 2000 if a1L < Fraction(52, 100) else (1000 if a1L < Fraction(58, 100) else 360)
            lb, mode, _ = certify_2d_box_fourier(a1L, a1R, a2L, a2R, arb(1), n_m2=n_m2)
            if lb > target_2C:
                box_certs["T2_2C"].append([str(a1L), str(a1R), str(a2L), str(a2R), mode, lb.str(10)])
                return (1, lb, [str(a1L), str(a1R), str(a2L), str(a2R), mode])
        assert depth < 5, f"2C failed on [{a1L},{a1R}]x[{a2L},{a2R}]"
        a1M = (a1L + a1R) / 2
        a2M = (a2L + a2R) / 2
        cnt = 0
        min_lb = arb(10)
        worst = None
        for (xL, xR) in [(a1L, a1M), (a1M, a1R)]:
            for (yL, yR) in [(a2L, a2M), (a2M, a2R)]:
                c, l, w = certify_box_2C(xL, xR, yL, yR, depth + 1)
                cnt += c
                if l < min_lb:
                    min_lb = l
                    worst = w
        return (cnt, min_lb, worst)

    cnt_2C = 0
    min_LB_2C = arb(10)
    worst_2C = None
    a1_edges = [Fraction(45 + 2 * i, 100) for i in range(16)] + [Fraction(76, 100)]
    a2_edges = [Fraction(45 + 2 * j, 100) for j in range(15)]
    for i in range(len(a1_edges) - 1):
        a1L, a1R = a1_edges[i], a1_edges[i + 1]
        for j in range(len(a2_edges) - 1):
            a2L, a2R = a2_edges[j], a2_edges[j + 1]
            c, l, w = certify_box_2C(a1L, a1R, a2L, a2R)
            cnt_2C += c
            if l < min_LB_2C:
                min_LB_2C = l
                worst_2C = w
    assert min_LB_2C > target_2C
    print(f"[PASS] Regime 2C ({cnt_2C} boxes): min LB = {min_LB_2C.str(12)} (margin = {(min_LB_2C - V_inf).str(8)}) at {worst_2C}", flush=True)
    certs["T2_regime_2C_boxes"] = cnt_2C
    certs["T2_regime_2C_min_LB"] = min_LB_2C.str(12)
    certs["T2_regime_2C_worst"] = worst_2C

    # --- Regime 2D: Pure analytic Ball (1986) + Chernoff for a1 in [19/25, 1) ---
    a1_2D = arb_q(Fraction(19, 25))
    deriv_2D = arb(1) / ((arb(1) + a1_2D) * (arb(2) * (arb(1) - a1_2D * a1_2D)).sqrt()) - V_inf
    assert deriv_2D > arb(0)
    val_2D = (arb_q(Fraction(1, 2)) - ((arb(1) - a1_2D) / (arb(2) * (arb(1) + a1_2D))).sqrt()
              - (-arb_q(Fraction(3, 2)) * (arb(1) + a1_2D) / (arb(1) - a1_2D)).exp()) / a1_2D
    assert val_2D > V_inf
    print(f"[PASS] Regime 2D (a1 in [19/25, 1]): deriv >= {deriv_2D.str(10)} > 0, LB(19/25) = {val_2D.str(12)} > V_inf", flush=True)
    certs["T2_regime_2D_deriv"] = deriv_2D.str(12)
    certs["T2_regime_2D_LB"] = val_2D.str(12)

    # --- Theorem 3: Exact Edgeworth phase-transition threshold ---
    t_star = u_star / arb(2)
    t_edg = (arb(1) - arb_q(Fraction(2, 3)).sqrt()).sqrt() / arb(2)
    H4_edg = arb(144) * (t_edg ** 4) - arb(72) * (t_edg ** 2) + arb(3)
    assert H4_edg.contains(arb(0))
    assert t_star < t_edg and t_edg < arb_q(Fraction(1, 2))
    kr_ratio = V_inf * arb(17)
    print(f"[PASS] Theorem 3: t* = {t_star.str(15)} < t_Edg = {t_edg.str(15)} < 1/2; 17*V_inf = {kr_ratio.str(10)}", flush=True)
    certs["t_star"] = t_star.str(18)
    certs["t_edg"] = t_edg.str(18)
    certs["kr_improvement_factor"] = kr_ratio.str(12)

    out_path = Path(__file__).parent / "certificates.json"
    out_path.write_text(json.dumps(certs, indent=2) + "\n", encoding="utf-8")
    box_path = Path(__file__).parent / "box_certificates.json"
    box_path.write_text(json.dumps(box_certs, indent=2) + "\n", encoding="utf-8")
    print("\nALL ZERO-FLOAT FLINT-ARB CERTIFICATIONS PASSED!", flush=True)


if __name__ == "__main__":
    main()
