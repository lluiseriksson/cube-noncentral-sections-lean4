/-
  CubeSections.lean
  Pure Init-only Lean 4.36.0 formalization of the exact algebraic,
  combinatorial, Z[sqrt(2)], quadratic-minorant, Edgeworth Hermite,
  and rational partition-coverage pillars of:
    "Sharp Non-Central Hyperplane Sections of the Unit Cube:
     Exact Hadwiger-Hensley Threshold and the Sharp Konig-Rudelson Constant"
  Author: Lluis Eriksson
  All 26 theorems depend only on standard axioms subset of {propext, Quot.sound}.
-/

namespace CubeSections

/-! ### Helper lemma: `x * x >= 0` in `Int` (constructive, no Classical.choice) -/

theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  if hx : 0 <= x then
    exact Int.mul_nonneg hx hx
  else
    have hneg : 0 <= -x := by omega
    have hmul : 0 <= (-x) * (-x) := Int.mul_nonneg hneg hneg
    have heq : (-x) * (-x) = x * x := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    rw [heq] at hmul
    exact hmul

/-! ### Part 1: Exact Factorial Sub-Gaussian Inequality (Lemma 3 core) -/

def fact : Nat -> Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => simp [fact]
  | succ k ih =>
    simp only [fact]
    exact Nat.mul_pos (Nat.succ_pos k) ih

/-- Core combinatorial inequality `(2k + 1)! >= 6^k * k!` justifying
    `E[exp(lam * U)] = sinh(lam)/lam <= exp(lam^2 / 6)` for `U ~ Unif[-1, 1]`. -/
theorem factorial_subgaussian (k : Nat) : 6 ^ k * fact k <= fact (2 * k + 1) := by
  induction k with
  | zero => simp [fact]
  | succ m ih =>
    have hstep : 6 * (m + 1) <= (2 * m + 3) * (2 * m + 2) := by
      have hexp : (2 * m + 3) * (2 * m + 2) = (2 * m) * (2 * m) + 10 * m + 6 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        have h1 : 2 * m * 2 = 4 * m := by
          rw [Nat.mul_comm (2 * m) 2, ← Nat.mul_assoc]
        have h2 : 3 * (2 * m) = 6 * m := by
          rw [← Nat.mul_assoc]
        omega
      rw [hexp]
      omega
    have hrew : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
    rw [hrew]
    simp only [fact, Nat.pow_succ]
    calc
      6 ^ m * 6 * ((m + 1) * fact m)
          = (6 * (m + 1)) * (6 ^ m * fact m) := by ac_rfl
      _ <= ((2 * m + 3) * (2 * m + 2)) * fact (2 * m + 1) :=
            Nat.mul_le_mul hstep ih
      _ = (2 * m + 1 + 2) * ((2 * m + 1 + 1) * fact (2 * m + 1)) := by
            have h1 : 2 * m + 3 = 2 * m + 1 + 2 := by omega
            have h2 : 2 * m + 2 = 2 * m + 1 + 1 := by omega
            rw [h1, h2, Nat.mul_assoc]

/-! ### Part 2: Exact Ring Z[sqrt(2)] and Certified Ordering -/

/-- Elements `a + b * sqrt(2)` in `Z[sqrt(2)]`. -/
structure ZSqrt2 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace ZSqrt2

def zero : ZSqrt2 := ⟨0, 0⟩
def one : ZSqrt2 := ⟨1, 0⟩
def sqrt2 : ZSqrt2 := ⟨0, 1⟩
def ofInt (n : Int) : ZSqrt2 := ⟨n, 0⟩

def add (x y : ZSqrt2) : ZSqrt2 := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : ZSqrt2) : ZSqrt2 := ⟨-x.a, -x.b⟩
def sub (x y : ZSqrt2) : ZSqrt2 := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : ZSqrt2) : ZSqrt2 := ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩

instance : Add ZSqrt2 := ⟨add⟩
instance : Neg ZSqrt2 := ⟨neg⟩
instance : Sub ZSqrt2 := ⟨sub⟩
instance : Mul ZSqrt2 := ⟨mul⟩

/-- Exact real nonnegativity `a + b * sqrt(2) >= 0` expressed purely in `Int`. -/
def Nonneg (x : ZSqrt2) : Prop :=
  (0 <= x.a /\ 0 <= x.b) \/
  (0 <= x.a /\ x.b < 0 /\ 2 * x.b * x.b <= x.a * x.a) \/
  (x.a < 0 /\ 0 <= x.b /\ x.a * x.a <= 2 * x.b * x.b)

/-- Exact strict positivity `a + b * sqrt(2) > 0` expressed purely in `Int`. -/
def Pos (x : ZSqrt2) : Prop :=
  (0 < x.a /\ 0 <= x.b) \/
  (0 <= x.a /\ 0 < x.b) \/
  (0 < x.a /\ x.b < 0 /\ 2 * x.b * x.b < x.a * x.a) \/
  (x.a < 0 /\ 0 < x.b /\ x.a * x.a < 2 * x.b * x.b)

/-- `sqrt(2)^2 = 2` in `Z[sqrt(2)]`. -/
theorem sqrt2_sq : sqrt2 * sqrt2 = ofInt 2 := by
  decide

/-- The critical threshold `u* = sqrt(2) - 1` in `Z[sqrt(2)]`. -/
def uStar : ZSqrt2 := ⟨-1, 1⟩

/-- `u* > 0` in `Z[sqrt(2)]`. -/
theorem uStar_pos : Pos uStar := by
  right; right; right
  decide

/-- Exact identity `u*^2 + 2 * u* - 1 = 0`. -/
theorem uStar_minimal_poly : uStar * uStar + ofInt 2 * uStar - one = zero := by
  decide

/-- Exact threshold identity at `f_2`: `V_2(f_2, t*) = sqrt(2) - u* = 1`. -/
theorem f2_threshold_exact : sqrt2 - uStar = one := by
  decide

/-- Exact positive denominator `2 * (6 * u* - 1/2) = 12 * u* - 1 = 12*sqrt(2) - 13 > 0`. -/
theorem coeff_A_pos : Pos (ofInt 12 * uStar - one) := by
  right; right; right
  decide

/-- Exact positive coefficient `12 * u* + 1 = 12*sqrt(2) - 11 > 0`. -/
theorem coeff_B_pos : Pos (ofInt 12 * uStar + one) := by
  right; right; right
  decide

/-- Exact proof that the second root `s0 = (1 + 12*u*^2) / (sqrt(2)*(6*u* - 1/2))`
    satisfies `s0 < 11/10` (Regime 1C-alg), cleared of denominators in `Z[sqrt(2)]`:
    `11 * sqrt(2) * (12 * u* - 1) - 20 * (1 + 12 * u*^2) = -476 + 337 * sqrt(2) > 0`. -/
theorem s0_lt_eleven_tenths :
    Pos (ofInt 11 * sqrt2 * (ofInt 12 * uStar - one) - ofInt 20 * (one + ofInt 12 * uStar * uStar)) := by
  right; right; right
  decide

/-- Exact Regime 1D exponent certificate: `A1 = 3*(37/40 - u*)^2 / 4 > 3/40`,
    equivalently `10 * (37 - 40*u*)^2 > 1600`. -/
theorem regime_1D_A1_gt_xmax :
    Pos (ofInt 10 * (ofInt 37 - ofInt 40 * uStar) * (ofInt 37 - ofInt 40 * uStar) - ofInt 1600) := by
  right; right; left
  decide

end ZSqrt2

/-! ### Part 3: Constructive Algebraic Identities for Lemma 4 and Regime 1C-alg -/

/-- Exact integer square identity for Piece 2 of Lemma 4:
    `w^2 - 2*u*w + 2*u*w1 = (w - u)^2 + u*(2*w1 - u)`. -/
theorem lemma4_piece2_identity (w u w1 : Int) :
    w * w - 2 * u * w + 2 * u * w1 = (w - u) * (w - u) + u * (2 * w1 - u) := by
  have h1 : (w - u) * (w - u) = w * w - u * w - u * w + u * u := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hc : w * u = u * w := Int.mul_comm w u
    rw [hc]
    omega
  have h2 : 2 * u * w = u * w + u * w := by
    rw [Int.mul_assoc]
    have ht : 2 * (u * w) = u * w + u * w := by omega
    exact ht
  have h3 : u * (2 * w1 - u) = 2 * u * w1 - u * u := by
    rw [Int.mul_sub]
    have hc : u * (2 * w1) = 2 * u * w1 := by ac_rfl
    rw [hc]
  rw [h1, h2, h3]
  omega

/-- Nonnegativity of Piece 2 of Lemma 4 whenever `u >= 0` and `2*w1 >= u`. -/
theorem lemma4_piece2_nonneg (w u w1 : Int) (hu : 0 <= u) (hw1 : u <= 2 * w1) :
    0 <= w * w - 2 * u * w + 2 * u * w1 := by
  rw [lemma4_piece2_identity]
  have hsq : 0 <= (w - u) * (w - u) := int_sq_nonneg (w - u)
  have hterm : 0 <= u * (2 * w1 - u) := Int.mul_nonneg hu (by omega)
  omega

/-- Exact integer square identity for Piece 3 of Lemma 4:
    `w^2 - 4*u*w + 4*u^2 = (w - 2*u)^2 >= 0`. -/
theorem lemma4_piece3_nonneg (w u : Int) :
    0 <= w * w - 4 * u * w + 4 * u * u := by
  have h : w * w - 4 * u * w + 4 * u * u = (w - 2 * u) * (w - 2 * u) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have h1 : w * (2 * u) = 2 * (u * w) := by ac_rfl
    have h2 : 2 * u * w = 2 * (u * w) := by ac_rfl
    have h3 : 4 * u * w = 4 * (u * w) := by ac_rfl
    have h4 : 2 * u * (2 * u) = 4 * (u * u) := by
      calc
        2 * u * (2 * u) = (2 * 2) * (u * u) := by ac_rfl
        _ = 4 * (u * u) := by rfl
    have h5 : 4 * u * u = 4 * (u * u) := by ac_rfl
    rw [h1, h2, h3, h4, h5]
    omega
  rw [h]
  exact int_sq_nonneg (w - 2 * u)

/-- Exact doubled Regime 1C-alg polynomial identity in `s = a1 + a2`, `d = a1 - a2`:
    `2 * [12*u*(a1 + a2 - u - 2*a1*a2) - (1 - a1^2 - a2^2)]`
    `= (1 - 12*u)*s^2 + 24*u*s - (2 + 24*u^2) + (12*u + 1)*d^2`. -/
theorem regime_1C_alg_poly_identity (a1 a2 u : Int) :
    2 * (12 * u * (a1 + a2 - u - 2 * a1 * a2) - (1 - a1 * a1 - a2 * a2))
    = (1 - 12 * u) * ((a1 + a2) * (a1 + a2)) + 24 * u * (a1 + a2)
      - (2 + 24 * u * u) + (12 * u + 1) * ((a1 - a2) * (a1 - a2)) := by
  have hs : (a1 + a2) * (a1 + a2) = a1 * a1 + 2 * (a1 * a2) + a2 * a2 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hc : a2 * a1 = a1 * a2 := Int.mul_comm a2 a1
    rw [hc]
    omega
  have hd : (a1 - a2) * (a1 - a2) = a1 * a1 - 2 * (a1 * a2) + a2 * a2 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hc : a2 * a1 = a1 * a2 := Int.mul_comm a2 a1
    rw [hc]
    omega
  rw [hs, hd]
  simp only [Int.mul_add, Int.mul_sub, Int.add_mul, Int.sub_mul, Int.one_mul]
  have e1 : 2 * (12 * u * a1) = 24 * (u * a1) := by
    calc 2 * (12 * u * a1) = (2 * 12) * (u * a1) := by ac_rfl
    _ = 24 * (u * a1) := by rfl
  have e2 : 2 * (12 * u * a2) = 24 * (u * a2) := by
    calc 2 * (12 * u * a2) = (2 * 12) * (u * a2) := by ac_rfl
    _ = 24 * (u * a2) := by rfl
  have e3 : 2 * (12 * u * u) = 24 * (u * u) := by
    calc 2 * (12 * u * u) = (2 * 12) * (u * u) := by ac_rfl
    _ = 24 * (u * u) := by rfl
  have e4 : 2 * (12 * u * (2 * a1 * a2)) = 48 * (u * (a1 * a2)) := by
    calc 2 * (12 * u * (2 * a1 * a2)) = (2 * 12 * 2) * (u * (a1 * a2)) := by ac_rfl
    _ = 48 * (u * (a1 * a2)) := by rfl
  have e5 : 12 * u * (2 * (a1 * a2)) = 24 * (u * (a1 * a2)) := by
    calc 12 * u * (2 * (a1 * a2)) = (12 * 2) * (u * (a1 * a2)) := by ac_rfl
    _ = 24 * (u * (a1 * a2)) := by rfl
  have e6 : 24 * u * a1 = 24 * (u * a1) := by ac_rfl
  have e7 : 24 * u * a2 = 24 * (u * a2) := by ac_rfl
  have e8 : 24 * u * u = 24 * (u * u) := by ac_rfl
  rw [e1, e2, e3, e4, e5, e6, e7, e8]
  omega

/-- Exact vanishing of the Regime 1C-alg polynomial at `(a1, a2) = (1/sqrt(2), 1/sqrt(2))`,
    so `s = sqrt(2)` and `d = 0`:
    `q(sqrt(2)) = (1 - 12*u*)*2 + 24*u* * sqrt(2) - (2 + 24*u*^2) = 0`. -/
theorem regime_1C_alg_vanishes_at_f2 :
    (ZSqrt2.one - ZSqrt2.ofInt 12 * ZSqrt2.uStar) * ZSqrt2.ofInt 2
    + ZSqrt2.ofInt 24 * ZSqrt2.uStar * ZSqrt2.sqrt2
    - (ZSqrt2.ofInt 2 + ZSqrt2.ofInt 24 * ZSqrt2.uStar * ZSqrt2.uStar) = ZSqrt2.zero := by
  decide

/-! ### Part 4: Exact Edgeworth Hermite Sign-Change Theorem (Theorem 3) -/

/-- Fourth probabilists' Hermite polynomial `H_4(z) = z^4 - 6 z^2 + 3` evaluated at `z^2 = y`. -/
def H4_at_sq (y : Int) : Int := y * y - 6 * y + 3

/-- At `t = 1/2`, `z = 2*sqrt(3)*t = sqrt(3)`, so `z^2 = 3` and `H_4(sqrt(3)) = -6 < 0`,
    yielding the positive Edgeworth kurtosis coefficient `(-kappa_4/24)*(-6) = +3/10`. -/
theorem edgeworth_H4_at_half : H4_at_sq 3 = -6 := by
  decide

/-- At `t* = (sqrt(2)-1)/2`, `z^2 = 12 * t*^2 = 3 * u*^2 = 9 - 6*sqrt(2)`.
    In `Z[sqrt(2)]`, `H_4(2*sqrt(3)*t*) = (9 - 6*sqrt(2))^2 - 6*(9 - 6*sqrt(2)) + 3 > 0`,
    proving `t* < t_Edg < 1/2`. -/
theorem edgeworth_H4_pos_at_tStar :
    let y := ZSqrt2.ofInt 3 * ZSqrt2.uStar * ZSqrt2.uStar
    ZSqrt2.Pos (y * y - ZSqrt2.ofInt 6 * y + ZSqrt2.ofInt 3) := by
  right; right; left
  decide

/-- Exact root characterization of `t_Edg`: `(y - 3)^2 = 6` implies `y^2 - 6*y + 3 = 0`. -/
theorem edgeworth_root_identity (y : Int) (h : (y - 3) * (y - 3) = 6) :
    y * y - 6 * y + 3 = 0 := by
  have hexp : (y - 3) * (y - 3) = y * y - 6 * y + 9 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hc : y * 3 = 3 * y := Int.mul_comm y 3
    rw [hc]
    omega
  omega

/-! ### Part 5: Exact Rational Partition Coverage & Feasibility Certificates -/

/-- Exact check that `b0^2 <= 1 - aR^2` (i.e. `b0^2 + aR^2 <= 1`) for every Regime 1B/2B cutoff. -/
theorem regime_1B_cutoff1_feasible :
    (9 : Nat) * 9 * 400 + 17 * 17 * 400 <= 400 * 400 := by decide

theorem regime_1B_cutoff2_feasible :
    (7 : Nat) * 7 * 100 + 9 * 9 * 400 <= 400 * 100 := by decide

theorem regime_1B_cutoff3_feasible :
    (3 : Nat) * 3 * 1600 + 37 * 37 * 100 <= 100 * 1600 := by decide

theorem regime_2B_cutoff_feasible :
    (9 : Nat) * 9 * 625 + 19 * 19 * 400 <= 400 * 625 := by decide

/-- Constructive exact coverage of `[0, 1]` by Theorem 1 rational intervals (scaled by 40):
    `[0, 3/5] U [3/5, 17/20] U [17/20, 9/10] U [9/10, 37/40] U [37/40, 1]`. -/
theorem theorem1_partition_covers (x : Int) (h0 : 0 <= x) (h1 : x <= 40) :
    (0 <= x /\ x <= 24) \/
    (24 <= x /\ x <= 34) \/
    (34 <= x /\ x <= 36) \/
    (36 <= x /\ x <= 37) \/
    (37 <= x /\ x <= 40) := by
  if c1 : x <= 24 then
    exact Or.inl ⟨h0, c1⟩
  else if c2 : x <= 34 then
    exact Or.inr (Or.inl ⟨by omega, c2⟩)
  else if c3 : x <= 36 then
    exact Or.inr (Or.inr (Or.inl ⟨by omega, c3⟩))
  else if c4 : x <= 37 then
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, c4⟩)))
  else
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, h1⟩)))

/-- Constructive exact coverage of `[0, 1]` by Theorem 2 rational intervals (scaled by 100):
    `[0, 42/100] U [42/100, 45/100] U [45/100, 76/100] U [76/100, 1]`. -/
theorem theorem2_partition_covers (x : Int) (h0 : 0 <= x) (h1 : x <= 100) :
    (0 <= x /\ x <= 42) \/
    (42 <= x /\ x <= 45) \/
    (45 <= x /\ x <= 76) \/
    (76 <= x /\ x <= 100) := by
  if c1 : x <= 42 then
    exact Or.inl ⟨h0, c1⟩
  else if c2 : x <= 45 then
    exact Or.inr (Or.inl ⟨by omega, c2⟩)
  else if c3 : x <= 76 then
    exact Or.inr (Or.inr (Or.inl ⟨by omega, c3⟩))
  else
    exact Or.inr (Or.inr (Or.inr ⟨by omega, h1⟩))

/-- Exact check that `b0 * S_max >= 18 > 5 > 1/c1` for `b0 >= 3/10`, `S_max = 60`. -/
theorem analytic_tail_b0_Smax_bound : 3 * 60 >= 5 * 10 := by decide

end CubeSections
