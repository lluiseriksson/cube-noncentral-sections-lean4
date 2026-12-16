# Sharp Non-Central Hyperplane Sections of the Unit Cube

Verification repository and manuscript for:

**Sharp Non-Central Hyperplane Sections of the Unit Cube: Exact Hadwiger-Hensley Threshold and the Sharp Konig-Rudelson Constant**  
Author: **Lluis Eriksson**

## Main Theorems

Let $Q_n = [-1/2, 1/2]^n \subset \mathbb{R}^n$ ($n \ge 2$), $a \in S^{n-1}$, $t \ge 0$, and $V_n(a, t) = \operatorname{vol}_{n-1}(Q_n \cap \{x \in \mathbb{R}^n : \langle x, a \rangle = t\})$.

1. **Theorem 1 (Sharp Non-Central Hadwiger-Hensley Theorem & Equality Classification):**
   For every $n \ge 2$, every $a \in S^{n-1}$, and every $0 \le t \le t_* := (\sqrt{2}-1)/2$,
   $$V_n(a, t) \ge 1.$$
   The threshold $t_*$ is sharp in every dimension $n \ge 2$. Equality holds for $0 \le t < t_*$ if and only if $a = \pm e_i$, and at $t = t_*$ if and only if $a = \pm e_i$ or $a = (\pm e_i \pm e_j)/\sqrt{2}$ ($i \ne j$).

2. **Theorem 2 (Exact Sharp Konig-Rudelson Constant for All $t \in [0, 1/2]$):**
   For every $n \ge 2$, every $a \in S^{n-1}$, and every $0 \le t \le 1/2$,
   $$V_n(a, t) > \sqrt{\frac{6}{\pi}}\,e^{-3/2} \approx 0.3083606596,$$
   and this constant is sharp (attained in the limit $n \to \infty$ along $f_n = (1,\dots,1)/\sqrt{n}$ as $t \uparrow 1/2$), improving the $1/17$ lower bound of Konig and Rudelson (*Adv. Math.* 360, 2020, Theorem 1.1, $d=1$) by a factor of $5.2421\times$ to the exact dimension-free optimum.

3. **Theorem 3 (Quantitative $\|a\|_4^4$ Edgeworth Stability and Phase-Transition Threshold):**
   For all $n \ge 2$ and all $a \in S^{n-1}$ with $\|a\|_\infty \le 21/50$,
   $$V_n(a, 1/2) - \sqrt{\frac{6}{\pi}}\,e^{-3/2} \ge c_0\,\|a\|_4^4 \qquad (c_0 = 0.00244483075 > 0),$$
   with exact asymptotic leading coefficient $\frac{3}{10}\sqrt{6/\pi}\,e^{-3/2}\|a\|_4^4$, governed by the fourth-order Hermite sign change at $t_{\mathrm{Edg}} = \frac{1}{2}\sqrt{1 - \sqrt{2/3}} \approx 0.2141865$.

## Verification Layers

| Layer | Command | Scope |
|---|---|---|
| Zero-float FLINT/Arb certificate | `python verify/verify_zero_float.py` | Strict AST `(0,0,0)`, 40-dps FLINT `arb` ball arithmetic covering all analytic and interval/box regimes of Theorems 1, 2, 3 |
| 50-digit independent check | `python verify/hp_check.py` | Independent 50-digit `mpmath` cross-check (`HP_ALL_PASS`) |
| Test suite + negative controls | `pytest -W error -v` | AST gate, certificate schema, adversarial sharpness & boundary failure tests |
| Lean 4.36.0 (`Init`-only) | `cd lean && lake build CubeSections AuditAxioms` | 26 exact algebraic, combinatorial, `Z[sqrt(2)]`, Hermite, and rational-coverage theorems; standard axioms subset of `{propext, Quot.sound}` |
| Paper digit parity | `python verify/check_tex_parity.py` | Verifies every certified numerical constant in `paper/main.tex` matches `verify/certificates.json` |
