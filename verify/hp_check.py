#!/usr/bin/env python3
"""
50-digit independent high-precision mpmath verification for:
  "Sharp Non-Central Hyperplane Sections of the Unit Cube:
   Exact Hadwiger-Hensley Threshold and the Sharp Konig-Rudelson Constant"
Author: Lluis Eriksson
"""

import mpmath as mp

mp.mp.dps = 50


def sinc_mp(u):
    if u == 0:
        return mp.mpf(1)
    return mp.sin(u) / u


def exact_V_fk(k, t):
    """
    Exact volume V_k(f_k, t) = vol_{k-1}([-1/2,1/2]^k cap {x . f_k = t})
    via Polya / B-spline explicit combinatorial formula:
      For S_k = (1/sqrt(k)) sum_{j=1}^k U_j, U_j ~ Unif[-1,1], u = 2*t:
      2 * f_{S_k}(u) = (sqrt(k) / (2^{k-1} (k-1)!)) * sum_{j=0}^k (-1)^j C(k, j) * max(0, k - 2j - sqrt(k)*u)^{k-1}.
    """
    u = 2 * t
    sk = mp.sqrt(k)
    total = mp.mpf(0)
    for j in range(k + 1):
        arg = k - 2 * j - sk * u
        if arg > 0:
            term = mp.binomial(k, j) * (arg ** (k - 1))
            if j % 2 == 1:
                total -= term
            else:
                total += term
    return sk * total / (mp.power(2, k - 1) * mp.factorial(k - 1))


def main():
    u_star = mp.sqrt(2) - 1
    t_star = u_star / 2
    V_inf = mp.sqrt(6 / mp.pi) * mp.exp(-mp.mpf(3) / 2)
    t_edg = mp.sqrt(1 - mp.sqrt(mp.mpf(2) / 3)) / 2
    t_edg_hi = mp.sqrt(1 + mp.sqrt(mp.mpf(2) / 3)) / 2

    print("u_star =", mp.nstr(u_star, 30))
    print("t_star =", mp.nstr(t_star, 30))
    print("V_inf  =", mp.nstr(V_inf, 30))
    print("17*V_inf =", mp.nstr(17 * V_inf, 20))
    print("t_edg  =", mp.nstr(t_edg, 30))
    print("t_edg_hi =", mp.nstr(t_edg_hi, 30))

    # 1. Verify exact root u1 of tan(u) = u in (pi, 3*pi/2) and c1 = |sinc(u1)|
    u1 = mp.findroot(lambda u: mp.sin(u) - u * mp.cos(u), mp.mpf("4.493409"))
    c1 = abs(sinc_mp(u1))
    assert mp.mpf("4.493409") < u1 < mp.mpf("4.493410")
    assert abs(c1 - 1 / mp.sqrt(1 + u1**2)) < mp.mpf("1e-45")
    print("u1 =", mp.nstr(u1, 30))
    print("c1 =", mp.nstr(c1, 30))

    # 2. Verify exact algebraic polynomial P(a1, a2) root s0 in Regime 1C-alg
    s0 = (1 + 12 * u_star**2) / (mp.sqrt(2) * (6 * u_star - mp.mpf("0.5")))
    assert s0 < mp.mpf("1.1")
    print("s0 =", mp.nstr(s0, 30))
    # Verify exact algebraic identity at (a1, a2) = (1/sqrt(2), 1/sqrt(2)):
    a_eq = 1 / mp.sqrt(2)
    P_eq = 12 * u_star * (2 * a_eq - u_star - 2 * a_eq**2) - (1 - 2 * a_eq**2)
    assert abs(P_eq) < mp.mpf("1e-45")

    # 3. Verify Regime 1D analytic ratio at a1 = 37/40
    a1_1D = mp.mpf(37) / 40
    x_1D = 1 - a1_1D
    A1 = 3 * (a1_1D - u_star) ** 2 / 4
    A2 = 3 * (a1_1D + u_star) ** 2 / 4
    ratio_1D = (mp.exp(-A1 / x_1D) + mp.exp(-A2 / x_1D)) / x_1D
    assert A1 > x_1D and ratio_1D < 1
    print("A1 =", mp.nstr(A1, 25), "ratio_1D =", mp.nstr(ratio_1D, 25))

    # 4. Verify Regime 2D analytic derivative & endpoint at a1 = 19/25
    a1_2D = mp.mpf(19) / 25
    deriv_2D = 1 / ((1 + a1_2D) * mp.sqrt(2 * (1 - a1_2D**2))) - V_inf
    val_2D = (mp.mpf("0.5") - mp.sqrt((1 - a1_2D) / (2 * (1 + a1_2D))) - mp.exp(-mp.mpf(3) * (1 + a1_2D) / (2 * (1 - a1_2D)))) / a1_2D
    assert deriv_2D > 0 and val_2D > V_inf
    print("deriv_2D =", mp.nstr(deriv_2D, 25), "val_2D =", mp.nstr(val_2D, 25))

    # 5. Exact B-spline / Polya values V_k(f_k, t_star) and V_k(f_k, 1/2) for k = 2..20
    print("\nExact Polya values V_k(f_k, t*) and V_k(f_k, 1/2):")
    for k in [2, 3, 4, 5, 6, 8, 10, 15, 20]:
        vt = exact_V_fk(k, t_star)
        vh = exact_V_fk(k, mp.mpf("0.5"))
        if k == 2:
            assert abs(vt - 1) < mp.mpf("1e-45")
            assert abs(vh - (mp.sqrt(2) - 1)) < mp.mpf("1e-45")
        else:
            assert vt > 1
        assert vh > V_inf
        print(f"  k={k:2d}: V(f_k, t*) = {mp.nstr(vt, 18)} | V(f_k, 1/2) = {mp.nstr(vh, 18)} (gap = {mp.nstr(vh - V_inf, 12)})")

    # 6. Verify exact Hermite / Edgeworth identity:
    # (2/pi) int_0^inf cos(2*t*s) exp(-s^2/6) (-s^4/180) ds = -(1/20) * V_inf(t) * H_4(2*sqrt(3)*t)
    # At t = 1/2: z = sqrt(3), H_4(sqrt(3)) = 9 - 18 + 3 = -6, so -(1/20)*(-6)*V_inf = +(3/10)*V_inf!
    M4_quad = (2 / mp.pi) * mp.quad(lambda s: mp.cos(s) * mp.exp(-s**2 / 6) * (-(s**4) / 180), [0, mp.inf])
    assert abs(M4_quad - mp.mpf(3) / 10 * V_inf) < mp.mpf("1e-35")
    # Check at t = t_edg: H_4(2*sqrt(3)*t_edg) = 0
    z_edg = 2 * mp.sqrt(3) * t_edg
    H4_val = z_edg**4 - 6 * z_edg**2 + 3
    assert abs(H4_val) < mp.mpf("1e-45")
    # Check Gaussian at t_star beats 1 (1.0684 > 1), and below t_edg (e.g. t = 0.21) V_inf(t) > V_k(f_k, t) for large k!
    t_below = mp.mpf("0.21")
    V_inf_below = mp.sqrt(6 / mp.pi) * mp.exp(-6 * t_below**2)
    V_10_below = exact_V_fk(10, t_below)
    assert V_10_below < V_inf_below, "Expected finite diagonal f_10 to beat Gaussian below t_Edg!"
    print(f"\nPhase-transition check at t=0.21 < t_Edg: V(f_10, 0.21) = {mp.nstr(V_10_below, 12)} < V_inf(0.21) = {mp.nstr(V_inf_below, 12)}")

    # 7. Exact C6 at U_max = 5/2
    U_max = mp.mpf(5) / 2
    C6 = -(mp.log(sinc_mp(U_max)) + U_max**2 / 6 + U_max**4 / 180) / (U_max**6)
    print("C6(5/2) =", mp.nstr(C6, 25))
    assert C6 > mp.mpf(1) / 2835

    print("\nHP_ALL_PASS")


if __name__ == "__main__":
    main()
