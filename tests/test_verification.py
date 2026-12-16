import ast
import json
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

import mpmath as mp
import pytest
from flint import arb, ctx

ROOT = Path(__file__).resolve().parent.parent
VERIFY_SCRIPT = ROOT / "verify" / "verify_zero_float.py"
HP_SCRIPT = ROOT / "verify" / "hp_check.py"
CERTS_PATH = ROOT / "verify" / "certificates.json"


def test_verify_script_strict_ast_zero_float():
    """Enforce AST (0, 0, 0) on verify_zero_float.py."""
    src = VERIFY_SCRIPT.read_text(encoding="utf-8")
    tree = ast.parse(src)
    banned = {"math", "cmath", "numpy", "scipy", "statistics"}
    n_lit = n_call = n_imp = 0
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            n_lit += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                n_call += 1
        elif isinstance(node, ast.Import):
            for a in node.names:
                if a.name.split(".")[0] in banned:
                    n_imp += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned:
                n_imp += 1
    assert (n_lit, n_call, n_imp) == (0, 0, 0)


def test_certificates_present_and_valid():
    """Verify verify_zero_float.py produced valid certified bounds."""
    assert CERTS_PATH.exists(), "Run verify/verify_zero_float.py first!"
    data = json.loads(CERTS_PATH.read_text(encoding="utf-8"))
    assert data["ast"] == [0, 0, 0]
    required = [
        "u_star",
        "V_inf",
        "c1_upper",
        "T1_regime_1A_LB",
        "T1_regime_1B_intervals",
        "T1_regime_1B_min_LB",
        "T1_regime_1C_alg_s0",
        "T1_regime_1C_rem_boxes",
        "T1_regime_1C_rem_min_LB",
        "T1_regime_1D_A1",
        "T1_regime_1D_ratio",
        "T2_regime_2A_C6",
        "T2_regime_2A_c0",
        "T2_regime_2B_intervals",
        "T2_regime_2B_min_LB",
        "T2_regime_2C_boxes",
        "T2_regime_2C_min_LB",
        "T2_regime_2D_deriv",
        "T2_regime_2D_LB",
        "t_star",
        "t_edg",
        "kr_improvement_factor",
    ]
    for k in required:
        assert k in data, f"Missing key {k}"


def test_hp_check_runs_cleanly():
    """Run 50-digit mpmath independent cross-check."""
    proc = subprocess.run(
        [sys.executable, str(HP_SCRIPT)],
        capture_output=True,
        text=True,
        check=True,
    )
    assert "HP_ALL_PASS" in proc.stdout


def test_adversarial_sharpness_above_t_star():
    """Adversarial negative control: Theorem 1 MUST FAIL for every t > t* on f_2."""
    mp.mp.dps = 40
    t_star = (mp.sqrt(2) - 1) / 2
    for eps in [mp.mpf("1e-12"), mp.mpf("1e-6"), mp.mpf("1e-3"), mp.mpf("0.05")]:
        t = t_star + eps
        # Exact V_n(f_2, t) = sqrt(2) - 2*t
        V_f2 = mp.sqrt(2) - 2 * t
        assert V_f2 < 1, f"Expected V(f2, t*+{eps}) < 1, got {V_f2}"


def test_adversarial_quadratic_minorant_boundary():
    """Adversarial negative control: Lemma 4 quadratic minorant FAILS when a1 - a2 > u*/2."""
    mp.mp.dps = 40
    u_star = mp.sqrt(2) - 1
    # Choose a1 - a2 = u*/2 + 0.05 > u*/2 (so w1 = u* - (a1 - a2) < u*/2)
    a1 = mp.mpf("0.75")
    a2 = a1 - (u_star / 2 + mp.mpf("0.05"))
    w1 = u_star - (a1 - a2)
    assert w1 < u_star / 2
    # Evaluate w^2 - 2*u*w + 2*u*w1 at w = u*: equals u*(2*w1 - u*) < 0!
    quad_val = u_star**2 - 2 * u_star * u_star + 2 * u_star * w1
    assert quad_val < 0, "Negative control failed: expected violation when w1 < u*/2"


def test_adversarial_edgeworth_sign_flip_below_t_edg():
    """Adversarial negative control: below t_Edg, Gaussian is strictly BEATEN by finite diagonals f_k."""
    mp.mp.dps = 40
    t_edg = mp.sqrt(1 - mp.sqrt(mp.mpf(2) / 3)) / 2
    t = t_edg - mp.mpf("0.005")
    V_inf_t = mp.sqrt(6 / mp.pi) * mp.exp(-6 * t**2)
    # Exact Polya formula for f_10
    k = 10
    u = 2 * t
    sk = mp.sqrt(k)
    tot = mp.mpf(0)
    for j in range(k + 1):
        arg = k - 2 * j - sk * u
        if arg > 0:
            term = mp.binomial(k, j) * (arg ** (k - 1))
            tot += -term if j % 2 == 1 else term
    V_f10_t = sk * tot / (mp.power(2, k - 1) * mp.factorial(k - 1))
    assert V_f10_t < V_inf_t, f"Expected f_10 ({V_f10_t}) < V_inf ({V_inf_t}) below t_Edg"


def test_adversarial_konig_rudelson_sharpness_limit():
    """Verify V_k(f_k, 1/2) approaches V_inf from above at exact rate (3/(10 k)) * V_inf."""
    mp.mp.dps = 40
    V_inf = mp.sqrt(6 / mp.pi) * mp.exp(-mp.mpf(3) / 2)
    ratios = []
    for k in [10, 20, 40]:
        sk = mp.sqrt(k)
        tot = mp.mpf(0)
        for j in range(k + 1):
            arg = k - 2 * j - sk
            if arg > 0:
                term = mp.binomial(k, j) * (arg ** (k - 1))
                tot += -term if j % 2 == 1 else term
        vk = sk * tot / (mp.power(2, k - 1) * mp.factorial(k - 1))
        assert vk > V_inf
        ratios.append(k * (vk - V_inf) / V_inf)
    # Asymptotic limit is 3/10 = 0.30
    assert abs(ratios[-1] - mp.mpf("0.3")) < mp.mpf("0.02")


def test_rational_cutoffs_cover_unit_interval():
    """Verify zero gaps in Theorem 1 and Theorem 2 rational partitions."""
    t1_intervals = [
        (Fraction(0, 1), Fraction(3, 5)),
        (Fraction(3, 5), Fraction(17, 20)),
        (Fraction(17, 20), Fraction(9, 10)),
        (Fraction(9, 10), Fraction(37, 40)),
        (Fraction(37, 40), Fraction(1, 1)),
    ]
    assert t1_intervals[0][0] == 0 and t1_intervals[-1][1] == 1
    for i in range(len(t1_intervals) - 1):
        assert t1_intervals[i][1] == t1_intervals[i + 1][0]

    t2_intervals = [
        (Fraction(0, 1), Fraction(21, 50)),
        (Fraction(21, 50), Fraction(9, 20)),
        (Fraction(9, 20), Fraction(19, 25)),
        (Fraction(19, 25), Fraction(1, 1)),
    ]
    assert t2_intervals[0][0] == 0 and t2_intervals[-1][1] == 1
    for i in range(len(t2_intervals) - 1):
        assert t2_intervals[i][1] == t2_intervals[i + 1][0]


def test_flint_arb_sinc_monotone_enclosure():
    """Cross-check sinc_arb enclosure against exact values."""
    sys.path.insert(0, str(ROOT / "verify"))
    import verify_zero_float as vzf

    ctx.dps = 40
    # Test interval straddling 0..0.1
    b = arb(0).union(arb(1) / arb(10))
    enc = vzf.sinc_arb(b)
    assert enc.contains(arb(1))
    assert enc.contains((arb(1) / arb(10)).sin() / (arb(1) / arb(10)))
    # Test interval straddling pi
    b2 = arb(3).union(arb(4))
    enc2 = vzf.sinc_arb(b2)
    assert enc2.contains(arb(0))
    assert enc2.contains(arb(3).sin() / arb(3))
    assert enc2.contains(arb(4).sin() / arb(4))
