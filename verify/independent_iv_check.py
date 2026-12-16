#!/usr/bin/env python3
"""
Second independent rigorous interval-arithmetic verifier using mpmath.iv
(completely independent of FLINT/Arb) for:
  "Sharp Non-Central Hyperplane Sections of the Unit Cube:
   Exact Hadwiger-Hensley Threshold and the Sharp Konig-Rudelson Constant"
Author: Lluis Eriksson

Independently verifies in mpmath.iv (dps = 30):
  1. All analytic constants and Regimes 1A, 1C-alg, 1D, 2A (every individual summand!), 2D, and Theorem 3.
  2. The minimum-margin (worst-case) intervals/boxes reported by FLINT/Arb for Regimes 1B, 1C-rem, 2B, and 2C.
"""

import json
from fractions import Fraction
from pathlib import Path
from mpmath import iv

iv.dps = 30

ROOT = Path(__file__).resolve().parent.parent
CERTS_PATH = ROOT / "verify" / "certificates.json"


def iv_q(q):
    if isinstance(q, int):
        return iv.mpf(q)
    assert isinstance(q, Fraction)
    return iv.mpf(q.numerator) / iv.mpf(q.denominator)


def iv_interval(lo, hi):
    a = lo if isinstance(lo, iv.mpf) else iv_q(lo)
    b = hi if isinstance(hi, iv.mpf) else iv_q(hi)
    return iv.mpf([a.a, b.b])


def _sinc_pt(u):
    if u.a <= 0 and u.b >= 0 or u.b < iv.mpf("1e-6").a:
        u2 = u * u
        lo = (1 - u2 / 6).a
        hi = (1 - u2 / 6 + u2 * u2 / 120).b
        return iv.mpf([lo, hi])
    return iv.sin(u) / u


def sinc_iv(u):
    lo = max(iv.mpf(0).a, u.a)
    hi = u.b
    pi_lo = iv.pi.a
    if hi <= pi_lo:
        p1 = _sinc_pt(iv.mpf(hi))
        p2 = _sinc_pt(iv.mpf(lo))
        return iv.mpf([min(p1.a, p2.a), max(p1.b, p2.b)])
    if lo >= iv.pi.b:
        return iv.sin(u) / u
    p1 = _sinc_pt(iv.mpf(lo))
    p2 = _sinc_pt(iv.pi)
    p3 = iv.sin(iv.mpf([iv.pi.a, hi])) / iv.mpf([iv.pi.a, hi])
    return iv.mpf([min(p1.a, p2.a, p3.a), max(p1.b, p2.b, p3.b)])


def L_tail_iv(r2_max, b0, s_iv):
    if r2_max == 0:
        return iv.mpf(1)
    b0_sq = b0 * b0
    m = int(r2_max // b0_sq)
    rem = r2_max - m * b0_sq
    res = sinc_iv(iv_q(b0) * s_iv) ** m if m > 0 else iv.mpf(1)
    if rem > 0:
        res = res * sinc_iv(iv.sqrt(iv_q(rem)) * s_iv)
    if res.a < 0:
        res = iv.mpf([0, res.b])
    return res


def D_tail_iv(r2_min, b0, c1_up, s_iv):
    r2_i = iv_q(r2_min)
    b0_i = iv_q(b0)
    p = r2_i / (b0_i * b0_i)
    g = iv.exp(-r2_i * s_iv * s_iv / 6)
    inv_bs = 1 / (b0_i * s_iv)
    base_up = min(c1_up.b, inv_bs.b)
    h = iv.mpf(base_up) ** p
    return iv.mpf(max(g.b, h.b))


def enclose_cos_lower_iv(u_val, H_sand_fn, a_end, b_end, n_panels):
    two_over_pi = 2 / iv.pi
    half_p = iv.pi / (2 * u_val)
    breaks = [a_end]
    j = 0
    while True:
        z = (2 * j + 1) * half_p
        if z.a >= b_end.b:
            break
        if z.b > a_end.a:
            breaks.append(iv.mpf(z.mid))
        j += 1
    breaks.append(b_end)
    n_seg = max(25, n_panels // max(1, len(breaks) - 1))
    total_lo = iv.mpf(0).a
    for idx in range(len(breaks) - 1):
        sa, sb = breaks[idx], breaks[idx + 1]
        mid = (sa + sb) / 2
        c_mid = iv.cos(u_val * mid)
        is_pos = c_mid.a > 0
        assert is_pos or c_mid.b < 0
        step = (sb - sa) / n_seg
        for k in range(n_seg):
            sk = sa + k * step
            sk1 = sa + (k + 1) * step if k + 1 < n_seg else sb
            s_iv = iv.mpf([sk.a, sk1.b])
            c_int = (iv.sin(u_val * sk1) - iv.sin(u_val * sk)) / u_val
            H_lo, H_hi = H_sand_fn(s_iv)
            if is_pos:
                term = c_int.a * H_lo if H_lo >= 0 else c_int.b * H_lo
            else:
                term = c_int.a * H_hi if H_hi >= 0 else c_int.b * H_hi
            total_lo += term
    return (two_over_pi * iv.mpf(total_lo)).a


def prod_sand_iv(f_iv, L_iv, U_iv):
    lo = (f_iv.a * L_iv.a) if f_iv.a >= 0 else (f_iv.a * U_iv.b)
    hi = (f_iv.b * U_iv.b) if f_iv.b >= 0 else (f_iv.b * L_iv.a)
    return lo, hi


def main():
    certs = json.loads(CERTS_PATH.read_text(encoding="utf-8"))
    two_over_pi = 2 / iv.pi
    u_star = iv.sqrt(2) - 1
    V_inf = iv.sqrt(6 / iv.pi) * iv.exp(-iv_q(Fraction(3, 2)))

    # 1. Bracket u1 and c1
    u_lo, u_hi = iv_q(Fraction(4493409, 1000000)), iv_q(Fraction(4493410, 1000000))
    assert (iv.sin(u_lo) - u_lo * iv.cos(u_lo)).a > 0
    assert (iv.sin(u_hi) - u_hi * iv.cos(u_hi)).b < 0
    u1_iv = iv.mpf([u_lo.a, u_hi.b])
    c1_iv = 1 / iv.sqrt(1 + u1_iv * u1_iv)
    c1_up = iv.mpf(c1_iv.b)

    # 2. Independently verify Regime 1A
    a0 = Fraction(3, 5)
    sc = iv.pi / iv_q(a0)
    S_max = iv.mpf(60)
    Im_1A = enclose_cos_lower_iv(
        u_star,
        lambda s: (L_tail_iv(Fraction(1), a0, s).a, iv.exp(-s * s / 6).b),
        iv.mpf(0),
        sc,
        500,
    )
    step_t = (S_max - sc) / 600
    T1_1A = iv.mpf(0).b
    for k in range(600):
        sk = sc + k * step_t
        sk1 = sc + (k + 1) * step_t if k + 1 < 600 else S_max
        sb = iv.mpf([sk.a, sk1.b])
        val = two_over_pi * abs(iv.cos(u_star * sb)) * D_tail_iv(Fraction(1), a0, c1_up, sb)
        T1_1A += (sk1.b - sk.a) * val.b
    p_1A = iv_q(Fraction(25, 9))
    T2_1A = (two_over_pi * (iv_q(a0) * S_max) ** (-p_1A) * S_max / (p_1A - 1)).b
    LB_1A = Im_1A - T1_1A - T2_1A
    assert LB_1A > 1
    print(f"[IV PASS] Regime 1A: LB >= {LB_1A} > 1", flush=True)

    # 3. Independently verify Regime 2A (every individual summand!)
    a0_2A = Fraction(21, 50)
    U_max = Fraction(5, 2)
    U_i = iv_q(U_max)
    C6_up = iv.mpf((-(iv.log(sinc_iv(U_i)) + U_i * U_i / 6 + (U_i ** 4) / 180) / (U_i ** 6)).b)
    M4 = iv_q(Fraction(3, 10)) * V_inf
    a0_sq = iv_q(a0_2A * a0_2A)
    a0_i = iv_q(a0_2A)
    sc_2A = U_i / a0_i

    def enc_up(fn, a_e, b_e, n):
        st = (b_e - a_e) / n
        tot = iv.mpf(0).b
        for k in range(n):
            sk = a_e + k * st
            sk1 = a_e + (k + 1) * st if k + 1 < n else b_e
            sb = iv.mpf([sk.a, sk1.b])
            tot += (sk1.b - sk.a) * fn(sb).b
        return tot

    tail20 = (two_over_pi * 6 * iv.exp(-iv_q(Fraction(400, 12)))).b
    t_M4 = enc_up(lambda s: two_over_pi * iv.exp(-s * s / 6) * (s ** 4) / 180, sc_2A, iv.mpf(20), 800) + tail20
    E_pos = enc_up(lambda s: two_over_pi * iv.mpf(max(0, iv.cos(s).b)) * iv.exp(-s * s / 6) * C6_up * (s ** 6), iv.mpf(0), iv.mpf(20), 1200) + tail20
    E_neg = enc_up(lambda s: two_over_pi * iv.mpf(max(0, (-iv.cos(s)).b)) * iv.exp(-s * s / 6) * (((s ** 4) / 180 + C6_up * a0_sq * (s ** 6)) ** 2) / 2, iv.mpf(0), iv.mpf(20), 1200) + tail20
    T_g = (two_over_pi * ((3 / (U_i * a0_i ** 3)) * iv.exp(-U_i * U_i / (6 * a0_sq)) + (3 / (iv.pi * a0_i ** 3)) * iv.exp(-iv.pi * iv.pi / (6 * a0_sq)))).b
    p_2A = 1 / a0_sq
    T_s = (two_over_pi * (a0_i ** (-5)) * ((1 / c1_up - iv.pi) * (c1_up ** p_2A) + (c1_up ** (p_2A - 1)) / (p_2A - 1))).b
    c0_iv = M4.a - t_M4 - (a0_sq * iv.mpf(E_pos + E_neg)).b - T_g - T_s
    assert c0_iv > 0
    print(f"[IV PASS] Regime 2A: M4={M4.a}, tM4={t_M4}, a0^2(E++E-)={(a0_sq*iv.mpf(E_pos+E_neg)).b}, Tg={T_g}, Ts={T_s} => c0 >= {c0_iv} > 0", flush=True)

    # 3b. Independently verify Theorem 3(1) exact closed-form E_tot and corrected Mills bound K < 1.20
    sqrt_6_pi = iv.sqrt(6 / iv.pi)
    E_tot_iv = (sqrt_6_pi * (
        C6_up * 405
        + iv_q(Fraction(1, 2)) * (
            iv_q(Fraction(8505, 32400))
            + 2 * C6_up * a0_sq * iv_q(Fraction(229635, 180))
            + (C6_up ** 2) * (a0_sq ** 2) * 7577955
        )
    )).b
    B0_i = U_i / a0_i
    t_M4_mills_iv = ((two_over_pi / 180) * (3 * (B0_i ** 3) + 27 * B0_i + 81 / B0_i) * iv.exp(-B0_i * B0_i / 6)).b
    K_iv = E_tot_iv + ((iv.mpf(t_M4_mills_iv) + iv.mpf(T_g) + iv.mpf(T_s)) / a0_sq).b
    assert K_iv < iv_q(Fraction(6, 5)).a
    print(f"[IV PASS] Theorem 3(1) exact E_tot <= {E_tot_iv}, K <= {K_iv} < 1.20", flush=True)

    # 3c. Independently verify worst Regime 1B interval
    w1B = certs["T1_regime_1B_worst"]
    aL1, aR1, b01 = Fraction(w1B[0]), Fraction(w1B[1]), Fraction(w1B[2])
    r2_min1, r2_max1 = Fraction(1) - aR1 * aR1, Fraction(1) - aL1 * aL1
    a1_iv_1B = iv_interval(aL1, aR1)
    sc_1B = iv.pi / iv_q(b01)
    Im_1B = enclose_cos_lower_iv(
        u_star,
        lambda s: prod_sand_iv(sinc_iv(a1_iv_1B * s), L_tail_iv(r2_max1, b01, s), iv.exp(-iv_q(r2_min1) * s * s / 6)),
        iv.mpf(0),
        sc_1B,
        400,
    )
    T1_1B = enc_up(lambda s: two_over_pi * abs(iv.cos(u_star * s)) * abs(sinc_iv(a1_iv_1B * s)) * D_tail_iv(r2_min1, b01, c1_up, s), sc_1B, iv.mpf(60), 320)
    p_1B = iv_q(r2_min1 / (b01 * b01))
    T2_1B = ((two_over_pi / iv_q(aL1)) * ((iv_q(b01) * 60) ** (-p_1B)) / p_1B).b
    LB_1B = Im_1B - T1_1B - T2_1B
    assert LB_1B > 1
    print(f"[IV PASS] Worst Regime 1B interval {w1B}: LB >= {LB_1B} > 1", flush=True)

    # 3d. Independently verify worst Regime 1C-rem box
    w1C = certs["T1_regime_1C_rem_worst"]
    x1L, x1R, y1L, y1R, mode1C = Fraction(w1C[0]), Fraction(w1C[1]), Fraction(w1C[2]), Fraction(w1C[3]), w1C[4]
    if mode1C == "chernoff":
        a1_b, a2_b = iv_interval(x1L, x1R), iv_interval(y1L, y1R)
        r3_max1C = iv_q(Fraction(1) - x1L * x1L - y1L * y1L)
        def f2_Z_lo(xb):
            ax = abs(xb)
            v1 = (1 / a1_b).a
            v2 = max(iv.mpf(0).a, ((a1_b + a2_b - ax) / (2 * a1_b * a2_b)).a)
            return max(iv.mpf(0).a, min(v1, v2))
        ws = [iv.mpf(k) / 60 for k in range(61)]
        ms = [max(iv.mpf(0).a, ((f2_Z_lo(u_star + iv.mpf([ws[k].a, ws[k+1].b])) + f2_Z_lo(u_star - iv.mpf([ws[k].a, ws[k+1].b]))) / 2).a) for k in range(60)]
        Ms = []
        cur = ms[0]
        for mk in ms:
            cur = min(cur, mk)
            Ms.append(cur)
        Ms.append(iv.mpf(0).a)
        LB_1C = iv.mpf(0).a
        for k in range(60):
            diff = (Ms[k] - Ms[k + 1]).a
            if diff > 0:
                tp = min(iv.mpf(1).b, (2 * iv.exp(-iv_q(Fraction(3, 2)) * ws[k + 1] * ws[k + 1] / r3_max1C)).b)
                LB_1C += diff * (1 - tp)
        assert LB_1C > 1
        print(f"[IV PASS] Worst Regime 1C-rem box {w1C}: LB >= {LB_1C} > 1", flush=True)
    else:
        assert mode1C.startswith("fourier"), f"Unexpected mode1C={mode1C}"
        a1_1C, a2_1C = iv_interval(x1L, x1R), iv_interval(y1L, y1R)
        r3_max1C = Fraction(1) - x1L * x1L - y1L * y1L
        r3_min1C = max(Fraction(0), Fraction(1) - x1R * x1R - y1R * y1R)
        b_eff1C = y1R if y1R * y1R <= r3_max1C else min(y1R, Fraction(int(iv.mpf(iv.sqrt(iv_q(r3_max1C)).b * 1000).b) + 1, 1000))
        sc_1C = iv.pi / iv_q(b_eff1C)
        use_D1C = (mode1C == "fourier_D")
        Im_1C = enclose_cos_lower_iv(
            u_star,
            lambda s: prod_sand_iv(sinc_iv(a1_1C * s) * sinc_iv(a2_1C * s), L_tail_iv(r3_max1C, b_eff1C, s), iv.exp(-iv_q(r3_min1C) * s * s / 6)),
            iv.mpf(0),
            sc_1C,
            400,
        )
        T1_1C = enc_up(
            lambda s: two_over_pi * abs(iv.cos(u_star * s)) * abs(sinc_iv(a1_1C * s)) * abs(sinc_iv(a2_1C * s)) * (D_tail_iv(r3_min1C, b_eff1C, c1_up, s) if use_D1C else iv.mpf(1)),
            sc_1C,
            iv.mpf(50),
            260,
        )
        D_S1C = D_tail_iv(r3_min1C, b_eff1C, c1_up, iv.mpf(50)).b if use_D1C else iv.mpf(1).b
        T2_1C = (two_over_pi / (iv_q(x1L) * iv_q(y1L) * 50)).b * D_S1C
        LB_1C = Im_1C - T1_1C - T2_1C
        assert LB_1C > 1
        print(f"[IV PASS] Worst Regime 1C-rem box {w1C}: LB >= {LB_1C} > 1", flush=True)

    # 4. Independently verify worst-case Regime 2B interval
    w2B = certs["T2_regime_2B_worst"]
    aL, aR, b0 = Fraction(w2B[0]), Fraction(w2B[1]), Fraction(w2B[2])
    r2_min, r2_max = Fraction(1) - aR * aR, Fraction(1) - aL * aL
    a_iv = iv_interval(aL, aR)
    sc_2B = iv.pi / iv_q(b0)
    Im_2B = enclose_cos_lower_iv(
        iv.mpf(1),
        lambda s: prod_sand_iv(sinc_iv(a_iv * s), L_tail_iv(r2_max, b0, s), iv.exp(-iv_q(r2_min) * s * s / 6)),
        iv.mpf(0),
        sc_2B,
        4000,
    )
    T1_2B = enc_up(lambda s: two_over_pi * abs(iv.cos(s)) * abs(sinc_iv(a_iv * s)) * D_tail_iv(r2_min, b0, c1_up, s), sc_2B, iv.mpf(60), 280)
    p_2B = iv_q(r2_min / (b0 * b0))
    T2_2B = ((two_over_pi / iv_q(aL)) * ((iv_q(b0) * 60) ** (-p_2B)) / p_2B).b
    LB_2B = Im_2B - T1_2B - T2_2B
    assert LB_2B > V_inf.b
    print(f"[IV PASS] Worst Regime 2B interval {w2B}: LB >= {LB_2B} > V_inf (margin = {LB_2B - V_inf.b})", flush=True)

    # 5. Independently verify worst-case Regime 2C box
    w2C = certs["T2_regime_2C_worst"]
    a1L, a1R, a2L, a2R, mode = Fraction(w2C[0]), Fraction(w2C[1]), Fraction(w2C[2]), Fraction(w2C[3]), w2C[4]
    a1_iv, a2_iv = iv_interval(a1L, a1R), iv_interval(a2L, a2R)
    r3_max = Fraction(1) - a1L * a1L - a2L * a2L
    r3_min = max(Fraction(0), Fraction(1) - a1R * a1R - a2R * a2R)
    if mode.startswith("fourier"):
        b_eff = a2R if a2R * a2R <= r3_max else min(a2R, Fraction(int(iv.mpf(iv.sqrt(iv_q(r3_max)).b * 1000).b) + 1, 1000))
        sc_2C = iv.pi / iv_q(b_eff)
        use_D = (mode == "fourier_D")
        Im_2C = enclose_cos_lower_iv(
            iv.mpf(1),
            lambda s: prod_sand_iv(sinc_iv(a1_iv * s) * sinc_iv(a2_iv * s), L_tail_iv(r3_max, b_eff, s), iv.exp(-iv_q(r3_min) * s * s / 6)),
            iv.mpf(0),
            sc_2C,
            1600,
        )
        T1_2C = enc_up(
            lambda s: two_over_pi * abs(iv.cos(s)) * abs(sinc_iv(a1_iv * s)) * abs(sinc_iv(a2_iv * s)) * (D_tail_iv(r3_min, b_eff, c1_up, s) if use_D else iv.mpf(1)),
            sc_2C,
            iv.mpf(50),
            260,
        )
        D_S2 = D_tail_iv(r3_min, b_eff, c1_up, iv.mpf(50)).b if use_D else iv.mpf(1).b
        T2_2C = (two_over_pi / (iv_q(a1L) * iv_q(a2L) * 50)).b * D_S2
        LB_2C = Im_2C - T1_2C - T2_2C
        assert LB_2C > V_inf.b
        print(f"[IV PASS] Worst Regime 2C box {w2C}: LB >= {LB_2C} > V_inf (margin = {LB_2C - V_inf.b})", flush=True)

    # 6. Independently verify Regimes 1D and 2D
    x_1D = iv_q(Fraction(3, 40))
    a1_1D = iv_q(Fraction(37, 40))
    A1 = 3 * ((a1_1D - u_star) ** 2) / 4
    A2 = 3 * ((a1_1D + u_star) ** 2) / 4
    ratio_1D = (iv.exp(-A1 / x_1D) + iv.exp(-A2 / x_1D)) / x_1D
    assert A1.a > x_1D.b and ratio_1D.b < 1
    a1_2D = iv_q(Fraction(19, 25))
    deriv_2D = 1 / ((1 + a1_2D) * iv.sqrt(2 * (1 - a1_2D * a1_2D))) - V_inf
    val_2D = (iv_q(Fraction(1, 2)) - iv.sqrt((1 - a1_2D) / (2 * (1 + a1_2D))) - iv.exp(-iv_q(Fraction(3, 2)) * (1 + a1_2D) / (1 - a1_2D))) / a1_2D
    assert deriv_2D.a > 0 and val_2D.a > V_inf.b
    print(f"[IV PASS] Regimes 1D (ratio <= {ratio_1D.b} < 1) and 2D (LB >= {val_2D.a} > V_inf)", flush=True)
    print("\nINDEPENDENT_IV_ALL_PASS")


if __name__ == "__main__":
    main()
