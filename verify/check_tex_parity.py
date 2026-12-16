#!/usr/bin/env python3
"""
Digit-by-digit parity check between verify/certificates.json and paper/main.tex.
Ensures every certified constant and interval/box count printed in paper/main.tex
agrees with the zero-float FLINT-Arb verifier output, and checks public prose
hygiene (zero '--', em-dash, en-dash in prose; canonical author 'Lluis Eriksson').
"""

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
CERTS_PATH = ROOT / "verify" / "certificates.json"
TEX_PATH = ROOT / "paper" / "main.tex"


def extract_mid_prefix(arb_str, digits=8):
    """Extract leading decimal digits from an arb string like '[1.00540484742 +/- 4.69e-12]'."""
    m = re.search(r"([0-9]+\.[0-9]+)", arb_str)
    assert m, f"Could not parse decimal from {arb_str}"
    val = m.group(1)
    return val[: digits + 2]  # e.g. '1.00540484'


def main():
    assert CERTS_PATH.exists(), "Missing verify/certificates.json"
    assert TEX_PATH.exists(), "Missing paper/main.tex"
    certs = json.loads(CERTS_PATH.read_text(encoding="utf-8"))
    tex = TEX_PATH.read_text(encoding="utf-8")

    # 1. Canonical author branding check (ZERO accent)
    assert "Lluis Eriksson" in tex, "Canonical author 'Lluis Eriksson' missing in paper/main.tex"
    assert "Lluís" not in tex and r"Llu\'is" not in tex and r"Llu\'{\i}s" not in tex, (
        "Accented author spelling found in paper/main.tex"
    )

    # 2. Zero '--', em-dash, en-dash in public prose (outside LaTeX comments / math / bib keys)
    for lineno, raw_line in enumerate(tex.splitlines(), start=1):
        line = raw_line.split("%", 1)[0]
        if "\u2014" in line or "\u2013" in line:
            raise AssertionError(f"Unicode dash found on line {lineno}: {raw_line}")
        if "--" in line:
            # Allow only inside \url{...}, \texttt{...}, or \bibitem / \cite / \ref
            stripped = re.sub(r"\\(url|texttt|cite|ref|label|bibitem)\{[^}]*\}", "", line)
            if "--" in stripped:
                raise AssertionError(f"Double hyphen '--' found in prose on line {lineno}: {raw_line}")

    # 3. Check exact counts and certified prefixes appear in paper/main.tex
    checks = [
        ("T1_regime_1A_LB", extract_mid_prefix(certs["T1_regime_1A_LB"], 7)),
        ("T1_regime_1B_intervals", str(certs["T1_regime_1B_intervals"])),
        ("T1_regime_1B_min_LB", extract_mid_prefix(certs["T1_regime_1B_min_LB"], 7)),
        ("T1_regime_1C_alg_s0", extract_mid_prefix(certs["T1_regime_1C_alg_s0"], 7)),
        ("T1_regime_1C_rem_boxes", str(certs["T1_regime_1C_rem_boxes"])),
        ("T1_regime_1C_rem_min_LB", extract_mid_prefix(certs["T1_regime_1C_rem_min_LB"], 7)),
        ("T1_regime_1D_A1", extract_mid_prefix(certs["T1_regime_1D_A1"], 7)),
        ("T1_regime_1D_ratio", extract_mid_prefix(certs["T1_regime_1D_ratio"], 7)),
        ("T2_regime_2A_C6", extract_mid_prefix(certs["T2_regime_2A_C6"], 9)),
        ("T2_regime_2A_c0", extract_mid_prefix(certs["T2_regime_2A_c0"], 8)),
        ("T3_uniform_K", extract_mid_prefix(certs["T3_uniform_K"], 6)),
        ("T2_regime_2B_intervals", str(certs["T2_regime_2B_intervals"])),
        ("T2_regime_2B_min_LB", extract_mid_prefix(certs["T2_regime_2B_min_LB"], 7)),
        ("T2_regime_2C_boxes", str(certs["T2_regime_2C_boxes"])),
        ("T2_regime_2C_min_LB", extract_mid_prefix(certs["T2_regime_2C_min_LB"], 7)),
        ("T2_regime_2D_deriv", extract_mid_prefix(certs["T2_regime_2D_deriv"], 7)),
        ("T2_regime_2D_LB", extract_mid_prefix(certs["T2_regime_2D_LB"], 7)),
        ("V_inf", extract_mid_prefix(certs["V_inf"], 8)),
        ("t_star", extract_mid_prefix(certs["t_star"], 8)),
        ("t_edg", extract_mid_prefix(certs["t_edg"], 8)),
        ("kr_improvement_factor", extract_mid_prefix(certs["kr_improvement_factor"], 4)),
    ]
    missing = []
    for key, token in checks:
        if token not in tex:
            missing.append((key, token))
    if missing:
        print("PARITY MISMATCH:", missing, file=sys.stderr)
        sys.exit(1)

    print(f"TEX PARITY CHECK PASSED ({len(checks)}/{len(checks)} certified tokens matched, 0 prose dashes, canonical author OK).")


if __name__ == "__main__":
    main()
