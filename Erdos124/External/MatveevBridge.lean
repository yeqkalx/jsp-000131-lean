import Matveev.Consequences
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Exponential

/-!
# Specialized consequences of Matveev's theorem

This file exports three concrete consequences of Matveev's theorem for two fixed
multiplicatively independent natural numbers `a`, `b ≥ 2`, in the forms used in
`paper/Powers.tex`:

* `three_rational_log_bound`: a lower bound for `a^p b^q x - 1` with `x` a positive
  rational number of bounded logarithmic height;
* `two_log_lower_bound`: lower bounds for `p log a - q log b` and `a^p b^(-q) - 1`;
* `exp_separation`: separation of the numbers `exp (q log b - p log a)` for distinct
  integer pairs in a bounded box.
-/

open NumberField Height Real Finset

namespace Erdos124.External

/-- Two natural numbers are multiplicatively independent if no nontrivial integer
power relation holds between them. -/
def MultiplicativelyIndependent (a b : ℕ) : Prop :=
  ∀ m n : ℤ, (a : ℝ) ^ m * (b : ℝ) ^ n = 1 → m = 0 ∧ n = 0

/-- Logarithmic height of a rational number: the logarithm of the larger of numerator
and denominator in lowest terms. -/
noncomputable def rationalLogHeight (x : ℚ) : ℝ :=
  Real.log ((max x.num.natAbs x.den : ℕ) : ℝ)

lemma rationalLogHeight_eq_logHeight₁ (x : ℚ) :
    rationalLogHeight x = Height.logHeight₁ x := by
  rw [rationalLogHeight, Rat.logHeight₁_eq_log_max]

lemma rationalLogHeight_nonneg (x : ℚ) : 0 ≤ rationalLogHeight x := by
  rw [rationalLogHeight]
  apply Real.log_nonneg
  have hden : 1 ≤ x.den := x.den_pos
  have hmax : 1 ≤ max x.num.natAbs x.den := le_trans hden (le_max_right _ _)
  exact_mod_cast hmax

private lemma logHeight₁_natCast_of_two_le (a : ℕ) (ha : 2 ≤ a) :
    Height.logHeight₁ (a : ℚ) = Real.log (a : ℝ) := by
  haveI : NeZero a := ⟨by omega⟩
  simpa using Rat.logHeight₁_natCast a

private lemma max_one_le_one_add {x H : ℝ} (hx : x ≤ H) (hH : 0 ≤ H) :
    max 1 x ≤ 1 + H := by
  exact max_le (by linarith) (by linarith)

private lemma exp_one_mul_max_one_le_sq (M : ℝ) (hM : 0 ≤ M) :
    Real.exp 1 * max 1 M ≤ (2 + M) ^ 2 := by
  have he : Real.exp 1 ≤ 3 := le_of_lt Real.exp_one_lt_three
  have h3 : 3 * max 1 M ≤ (2 + M) ^ 2 := by
    rcases le_total M 1 with hM1 | hM1
    · rw [max_eq_left hM1]
      nlinarith
    · rw [max_eq_right hM1]
      nlinarith [sq_nonneg M]
  calc Real.exp 1 * max 1 M ≤ 3 * max 1 M := by
        exact mul_le_mul_of_nonneg_right he (le_trans zero_le_one (le_max_left _ _))
    _ ≤ (2 + M) ^ 2 := h3

private lemma zpow_eq_exp_mul_log {x : ℝ} (hx : 0 < x) (n : ℤ) :
    x ^ n = Real.exp ((n : ℝ) * Real.log x) := by
  rw [← Real.rpow_intCast x n, Real.rpow_def_of_pos hx]
  congr 1
  ring

private lemma exp_neg_mul_abs_le_abs_exp_sub_one {t B : ℝ} (hB : 0 ≤ B) (ht : |t| ≤ B) :
    Real.exp (-B) * |t| ≤ |Real.exp t - 1| := by
  rcases le_total 0 t with ht0 | ht0
  · have htB : t ≤ B := by rwa [abs_of_nonneg ht0] at ht
    have hexp : t ≤ Real.exp t - 1 := by linarith [Real.add_one_le_exp t]
    have hfac : Real.exp (-B) ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    have h1 : Real.exp (-B) * t ≤ t := mul_le_of_le_one_left ht0 hfac
    have h2 : Real.exp (-B) * t ≤ Real.exp t - 1 := h1.trans hexp
    rw [abs_of_nonneg ht0, abs_of_nonneg (le_trans ht0 hexp)]
    exact h2
  · have hneg : -t ≤ B := by
      rw [abs_of_nonpos ht0] at ht
      exact ht
    have hexp_neg : -t ≤ Real.exp (-t) - 1 := by linarith [Real.add_one_le_exp (-t)]
    have hle1 : Real.exp t ≤ 1 := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr ht0
    have hfactor : 1 - Real.exp t = Real.exp t * (Real.exp (-t) - 1) := by
      calc 1 - Real.exp t = Real.exp t * Real.exp (-t) - Real.exp t := by
            rw [← Real.exp_add, show t + -t = 0 by ring, Real.exp_zero]
        _ = Real.exp t * (Real.exp (-t) - 1) := by ring
    have h_exp_ge : Real.exp (-B) ≤ Real.exp t := by
      apply Real.exp_le_exp.mpr
      linarith
    have hnonneg : 0 ≤ -t := by linarith
    have h1 : Real.exp (-B) * (-t) ≤ Real.exp t * (Real.exp (-t) - 1) :=
      mul_le_mul h_exp_ge hexp_neg hnonneg (Real.exp_pos t).le
    have hnegeq : Real.exp t - 1 ≤ 0 := by linarith
    rw [abs_of_nonpos ht0, abs_of_nonpos hnegeq]
    rw [show -(Real.exp t - 1) = 1 - Real.exp t by ring, hfactor]
    exact h1

/-- **Three-rational logarithmic linear-form bound** (Powers.tex §4, §9.1, §11.3, §24.2,
§25.2). For multiplicatively independent `a, b ≥ 2` there is `C > 0`, depending only on
`a, b`, such that for all integers `p, q` with `|p|, |q| ≤ M`, every positive rational `x`
of logarithmic height at most `H`, and `a^p b^q x ≠ 1`,
`|a^p b^q x - 1| ≥ exp (-C (1 + H) log (2 + M))`. -/
theorem three_rational_log_bound (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hind : MultiplicativelyIndependent a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p q : ℤ) (M : ℕ) (x : ℚ) (H : ℝ),
      |(p : ℝ)| ≤ (M : ℝ) → |(q : ℝ)| ≤ (M : ℝ) →
      0 < x → rationalLogHeight x ≤ H →
      (a : ℝ) ^ p * (b : ℝ) ^ q * (x : ℝ) ≠ 1 →
      Real.exp (-C * (1 + H) * Real.log (2 + (M : ℝ))) ≤
        |(a : ℝ) ^ p * (b : ℝ) ^ q * (x : ℝ) - 1| := by
  let C0 : ℝ := Real.exp 1 / 2 * (3 : ℝ) ^ (4.5 : ℝ) * 30 ^ (3 + 3) *
    max 1 (Real.log (a : ℝ)) * max 1 (Real.log (b : ℝ))
  have hmaxa_pos : 0 < max 1 (Real.log (a : ℝ)) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hmaxb_pos : 0 < max 1 (Real.log (b : ℝ)) :=
    lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC0_pos : 0 < C0 := by
    have h3 : 0 < (3 : ℝ) ^ (4.5 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
    have h30 : 0 < (30 : ℝ) ^ (3 + 3 : ℕ) := by positivity
    have he : 0 < Real.exp 1 / 2 := by positivity
    dsimp [C0]
    positivity
  refine ⟨2 * (C0 + 1), by positivity, ?_⟩
  intro p q M x H hp hq hx hH hne
  have hH0 : 0 ≤ H := le_trans (rationalLogHeight_nonneg x) hH
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  have hpn : p.natAbs ≤ M := by
    have h1 : ((p.natAbs : ℕ) : ℝ) ≤ (M : ℝ) := by
      rwa [Nat.cast_natAbs, Int.cast_abs]
    exact_mod_cast h1
  have hqn : q.natAbs ≤ M := by
    have h1 : ((q.natAbs : ℕ) : ℝ) ≤ (M : ℝ) := by
      rwa [Nat.cast_natAbs, Int.cast_abs]
    exact_mod_cast h1
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  let A : Fin 3 → ℚ := ![(a : ℚ), (b : ℚ), x]
  let E : Fin 3 → ℤ := ![p, q, 1]
  have hA0 : ∀ i, A i ≠ 0 := by
    intro i
    fin_cases i <;> simp [A, ha0, hb0, hx.ne']
  have hprod_cast : ((∏ i, A i ^ E i : ℚ) : ℝ) =
      (a : ℝ) ^ p * (b : ℝ) ^ q * (x : ℝ) := by
    simp [A, E, Fin.prod_univ_three]
  have h1 : (∏ i, A i ^ E i) ≠ 1 := by
    intro h
    apply hne
    rw [← hprod_cast, h]
    norm_num
  have key := Matveev.matveev_rat' A hA0 E h1
  rw [hprod_cast] at key
  have hsup_le_nat : (Finset.univ.sup fun j : Fin 3 => (E j).natAbs) ≤ max 1 M := by
    apply Finset.sup_le
    intro j _
    fin_cases j
    · simp only [E, Fin.zero_eta, Matrix.cons_val_zero]
      exact le_trans hpn (le_max_right _ _)
    · simp only [E, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact le_trans hqn (le_max_right _ _)
    · simp [E]
  have hsup_le_real :
      ((Finset.univ.sup fun j : Fin 3 => (E j).natAbs : ℕ) : ℝ) ≤ max 1 (M : ℝ) := by
    have h1 : ((Finset.univ.sup fun j : Fin 3 => (E j).natAbs : ℕ) : ℝ) ≤
        ((max 1 M : ℕ) : ℝ) := by exact_mod_cast hsup_le_nat
    push_cast at h1
    exact h1
  have hmax_sup_le :
      max 1 ((Finset.univ.sup fun j : Fin 3 => (E j).natAbs : ℕ) : ℝ) ≤ max 1 (M : ℝ) :=
    max_le (le_max_left _ _) hsup_le_real
  have hbase_le : Real.exp 1 *
      max 1 ((Finset.univ.sup fun j : Fin 3 => (E j).natAbs : ℕ) : ℝ) ≤
      (2 + (M : ℝ)) ^ 2 := by
    calc Real.exp 1 * max 1 ((Finset.univ.sup fun j : Fin 3 => (E j).natAbs : ℕ) : ℝ)
        ≤ Real.exp 1 * max 1 (M : ℝ) :=
          mul_le_mul_of_nonneg_left hmax_sup_le (le_of_lt (Real.exp_pos 1))
      _ ≤ (2 + (M : ℝ)) ^ 2 := exp_one_mul_max_one_le_sq (M : ℝ) hM0
  have hbase_pos : 0 < Real.exp 1 *
      max 1 ((Finset.univ.sup fun j : Fin 3 => (E j).natAbs : ℕ) : ℝ) := by
    apply mul_pos (Real.exp_pos 1)
    exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hA_height0 : Height.logHeight₁ (A 0) = Real.log (a : ℝ) := by
    simpa [A] using logHeight₁_natCast_of_two_le a ha
  have hA_height1 : Height.logHeight₁ (A 1) = Real.log (b : ℝ) := by
    simpa [A] using logHeight₁_natCast_of_two_le b hb
  have hA_height2 : Height.logHeight₁ (A 2) = rationalLogHeight x := by
    simpa [A] using (rationalLogHeight_eq_logHeight₁ x).symm
  have hprod_height : (∏ i, max 1 (Height.logHeight₁ (A i))) ≤
      max 1 (Real.log (a : ℝ)) * max 1 (Real.log (b : ℝ)) * (1 + H) := by
    rw [Fin.prod_univ_three]
    rw [hA_height0, hA_height1, hA_height2]
    have hxmax : max 1 (rationalLogHeight x) ≤ 1 + H := max_one_le_one_add hH hH0
    have hpos : 0 ≤ max 1 (Real.log (a : ℝ)) * max 1 (Real.log (b : ℝ)) :=
      mul_nonneg hmaxa_pos.le hmaxb_pos.le
    exact mul_le_mul_of_nonneg_left hxmax hpos
  have hCrat_le : Matveev.Crat A ≤ C0 * (1 + H) := by
    unfold Matveev.Crat
    dsimp [C0]
    have hcoeff_nonneg :
        0 ≤ Real.exp 1 / 2 * (3 : ℝ) ^ (4.5 : ℝ) * 30 ^ (3 + 3 : ℕ) := by positivity
    calc
      Real.exp 1 / 2 * (3 : ℝ) ^ (4.5 : ℝ) * 30 ^ (3 + 3 : ℕ) *
          ∏ i, max 1 (Height.logHeight₁ (A i))
          ≤ Real.exp 1 / 2 * (3 : ℝ) ^ (4.5 : ℝ) * 30 ^ (3 + 3 : ℕ) *
              (max 1 (Real.log (a : ℝ)) * max 1 (Real.log (b : ℝ)) * (1 + H)) :=
            mul_le_mul_of_nonneg_left hprod_height hcoeff_nonneg
      _ = (Real.exp 1 / 2 * (3 : ℝ) ^ (4.5 : ℝ) * 30 ^ (3 + 3 : ℕ) *
              max 1 (Real.log (a : ℝ)) * max 1 (Real.log (b : ℝ))) * (1 + H) := by ring
  have hCexp : 2 * (Matveev.Crat A + 1) ≤ 2 * (C0 + 1) * (1 + H) := by
    have h1 : Matveev.Crat A + 1 ≤ (C0 + 1) * (1 + H) := by
      calc Matveev.Crat A + 1 ≤ C0 * (1 + H) + (1 + H) := by linarith
        _ = (C0 + 1) * (1 + H) := by ring
    calc 2 * (Matveev.Crat A + 1) ≤ 2 * ((C0 + 1) * (1 + H)) := by linarith
      _ = 2 * (C0 + 1) * (1 + H) := by ring
  have hCrat_ge : 1 ≤ Matveev.Crat A := Matveev.Crat_ge (n := 3) (by norm_num) A
  have hneg : -(Matveev.Crat A + 1) ≤ 0 := by linarith
  have hmid : (2 + (M : ℝ)) ^ (-(2 * (Matveev.Crat A + 1))) ≤
      (Real.exp 1 * max 1 ((Finset.univ.sup fun j : Fin 3 => (E j).natAbs : ℕ) : ℝ)) ^
        (-(Matveev.Crat A + 1)) := by
    have hstep := Real.rpow_le_rpow_of_nonpos hbase_pos hbase_le hneg
    have h2Mnonneg : 0 ≤ 2 + (M : ℝ) := by linarith
    have heq : (2 + (M : ℝ)) ^ (-(2 * (Matveev.Crat A + 1))) =
        ((2 + (M : ℝ)) ^ 2) ^ (-(Matveev.Crat A + 1)) := by
      rw [← Real.rpow_natCast_mul h2Mnonneg 2 (-(Matveev.Crat A + 1))]
      congr 1
      ring
    rw [heq]
    exact hstep
  have htarget_le_mid : (2 + (M : ℝ)) ^ (-(2 * (C0 + 1) * (1 + H))) ≤
      (2 + (M : ℝ)) ^ (-(2 * (Matveev.Crat A + 1))) := by
    apply Real.rpow_le_rpow_of_exponent_le
    · linarith
    · linarith
  have hBpos : 0 < 2 + (M : ℝ) := by linarith
  have hrpow_eq : Real.exp (-(2 * (C0 + 1)) * (1 + H) * Real.log (2 + (M : ℝ))) =
      (2 + (M : ℝ)) ^ (-(2 * (C0 + 1) * (1 + H))) := by
    rw [Real.rpow_def_of_pos hBpos]
    congr 1
    ring
  calc
    Real.exp (-(2 * (C0 + 1)) * (1 + H) * Real.log (2 + (M : ℝ)))
        = (2 + (M : ℝ)) ^ (-(2 * (C0 + 1) * (1 + H))) := hrpow_eq
    _ ≤ (2 + (M : ℝ)) ^ (-(2 * (Matveev.Crat A + 1))) := htarget_le_mid
    _ ≤ (Real.exp 1 *
          max 1 ((Finset.univ.sup fun j : Fin 3 => (E j).natAbs : ℕ) : ℝ)) ^
        (-(Matveev.Crat A + 1)) := hmid
    _ ≤ |(a : ℝ) ^ p * (b : ℝ) ^ q * (x : ℝ) - 1| := key

/-- **Two-fixed-integer logarithmic linear-form bound** (Powers.tex §4.1, §20.1, §27.3).
For multiplicatively independent `a, b ≥ 2` there is `C > 0`, depending only on `a, b`,
such that for integers `p, q`, not both zero, with `|p|, |q| ≤ M`,
`|p log a - q log b| ≥ (2 + M) ^ (-C)` and `|a^p b^(-q) - 1| ≥ (2 + M) ^ (-C)`. -/
theorem two_log_lower_bound (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hind : MultiplicativelyIndependent a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p q : ℤ) (M : ℕ),
      (p ≠ 0 ∨ q ≠ 0) →
      |(p : ℝ)| ≤ (M : ℝ) → |(q : ℝ)| ≤ (M : ℝ) →
      ((2 + (M : ℝ)) ^ (-C) ≤
          |(p : ℝ) * Real.log (a : ℝ) - (q : ℝ) * Real.log (b : ℝ)|) ∧
        ((2 + (M : ℝ)) ^ (-C) ≤
          |(a : ℝ) ^ p * (b : ℝ) ^ (-q) - 1|) := by
  have ha0 : a ≠ 0 := by omega
  have hb0 : b ≠ 0 := by omega
  let A : Fin 2 → ℚ := ![(a : ℚ), (b : ℚ)]
  let C0 : ℝ := Matveev.Crat A
  have hC0_ge : 1 ≤ C0 := Matveev.Crat_ge (n := 2) (by norm_num) A
  let C : ℝ := 2 * (C0 + 1) + 1
  have hCpos : 0 < C := by dsimp [C]; linarith
  refine ⟨C, hCpos, ?_⟩
  intro p q M hpq hpm hqm
  have hpn : p.natAbs ≤ M := by
    have h1 : ((p.natAbs : ℕ) : ℝ) ≤ (M : ℝ) := by
      rwa [Nat.cast_natAbs, Int.cast_abs]
    exact_mod_cast h1
  have hqn : q.natAbs ≤ M := by
    have h1 : ((q.natAbs : ℕ) : ℝ) ≤ (M : ℝ) := by
      rwa [Nat.cast_natAbs, Int.cast_abs]
    exact_mod_cast h1
  have hA0 : ∀ i, A i ≠ 0 := by
    intro i
    fin_cases i <;> simp [A, ha0, hb0]
  let E : Fin 2 → ℤ := ![p, -q]
  have hprod_cast : ((∏ i, A i ^ E i : ℚ) : ℝ) =
      (a : ℝ) ^ p * (b : ℝ) ^ (-q) := by
    simp [A, E, Fin.prod_univ_two]
  have h1 : (∏ i, A i ^ E i) ≠ 1 := by
    intro h
    have hreal : (a : ℝ) ^ p * (b : ℝ) ^ (-q) = 1 := by
      rw [← hprod_cast, h]
      norm_num
    obtain ⟨hpz, hqnz⟩ := hind p (-q) hreal
    rcases hpq with hpne | hqne
    · exact hpne hpz
    · apply hqne
      omega
  have key := Matveev.matveev_rat' A hA0 E h1
  rw [hprod_cast] at key
  have hsup_le_nat : (Finset.univ.sup fun j : Fin 2 => (E j).natAbs) ≤ M := by
    apply Finset.sup_le
    intro j _
    fin_cases j
    · simpa [E] using hpn
    · simpa [E] using hqn
  have hsup_le_real :
      ((Finset.univ.sup fun j : Fin 2 => (E j).natAbs : ℕ) : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast hsup_le_nat
  have hmax_sup_le :
      max 1 ((Finset.univ.sup fun j : Fin 2 => (E j).natAbs : ℕ) : ℝ) ≤ max 1 (M : ℝ) :=
    max_le (le_max_left _ _) (le_trans hsup_le_real (le_max_right _ _))
  have hbase_le : Real.exp 1 *
      max 1 ((Finset.univ.sup fun j : Fin 2 => (E j).natAbs : ℕ) : ℝ) ≤
      (2 + (M : ℝ)) ^ 2 := by
    calc Real.exp 1 * max 1 ((Finset.univ.sup fun j : Fin 2 => (E j).natAbs : ℕ) : ℝ)
        ≤ Real.exp 1 * max 1 (M : ℝ) :=
          mul_le_mul_of_nonneg_left hmax_sup_le (le_of_lt (Real.exp_pos 1))
      _ ≤ (2 + (M : ℝ)) ^ 2 := exp_one_mul_max_one_le_sq (M : ℝ) (Nat.cast_nonneg M)
  have hbase_pos : 0 < Real.exp 1 *
      max 1 ((Finset.univ.sup fun j : Fin 2 => (E j).natAbs : ℕ) : ℝ) := by
    apply mul_pos (Real.exp_pos 1)
    exact lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hneg : -(C0 + 1) ≤ 0 := by linarith
  have hmid : (2 + (M : ℝ)) ^ (-(2 * (C0 + 1))) ≤
      (Real.exp 1 * max 1 ((Finset.univ.sup fun j : Fin 2 => (E j).natAbs : ℕ) : ℝ)) ^
        (-(C0 + 1)) := by
    have hstep := Real.rpow_le_rpow_of_nonpos hbase_pos hbase_le hneg
    have h2Mnonneg : 0 ≤ 2 + (M : ℝ) := by
      have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M; linarith
    have heq : ((2 + (M : ℝ)) ^ 2) ^ (-(C0 + 1)) =
        (2 + (M : ℝ)) ^ (-(2 * (C0 + 1))) := by
      rw [← Real.rpow_natCast_mul h2Mnonneg 2 (-(C0 + 1))]
      congr 1
      ring
    rw [← heq]
    exact hstep
  have hprod_strong : (2 + (M : ℝ)) ^ (-(2 * (C0 + 1))) ≤
      |(a : ℝ) ^ p * (b : ℝ) ^ (-q) - 1| := by
    exact le_trans hmid key
  have hB1 : (1 : ℝ) ≤ 2 + (M : ℝ) := by
    have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M; linarith
  have hprod_low : (2 + (M : ℝ)) ^ (-C) ≤
      |(a : ℝ) ^ p * (b : ℝ) ^ (-q) - 1| := by
    have htarget_le_strong : (2 + (M : ℝ)) ^ (-C) ≤
        (2 + (M : ℝ)) ^ (-(2 * (C0 + 1))) := by
      apply Real.rpow_le_rpow_of_exponent_le hB1
      dsimp [C]
      linarith
    exact le_trans htarget_le_strong hprod_strong
  let t : ℝ := (p : ℝ) * Real.log (a : ℝ) - (q : ℝ) * Real.log (b : ℝ)
  have ha_pos : 0 < (a : ℝ) := by
    exact_mod_cast (by omega : 0 < a)
  have hb_pos : 0 < (b : ℝ) := by
    exact_mod_cast (by omega : 0 < b)
  have hprod_exp : (a : ℝ) ^ p * (b : ℝ) ^ (-q) = Real.exp t := by
    rw [zpow_eq_exp_mul_log ha_pos p, zpow_eq_exp_mul_log hb_pos (-q), ← Real.exp_add]
    congr 1
    dsimp [t]
    push_cast
    ring
  rw [hprod_exp] at hprod_strong
  have hlog_low : (2 + (M : ℝ)) ^ (-C) ≤ |t| := by
    by_cases ht1 : |t| ≤ 1
    · have hsmall : |Real.exp t - 1| ≤ 2 * |t| := Real.abs_exp_sub_one_le ht1
      have hδ_le : (2 + (M : ℝ)) ^ (-(2 * (C0 + 1))) ≤ 2 * |t| :=
        le_trans hprod_strong hsmall
      have hBM : (0 : ℝ) < 2 + (M : ℝ) := by
        have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M; linarith
      have hB2 : (2 : ℝ) ≤ 2 + (M : ℝ) := by
        have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M; linarith
      have hδ_eq : (2 + (M : ℝ)) ^ (-C) * (2 + (M : ℝ)) =
          (2 + (M : ℝ)) ^ (-(2 * (C0 + 1))) := by
        calc (2 + (M : ℝ)) ^ (-C) * (2 + (M : ℝ))
            = (2 + (M : ℝ)) ^ (-C) * (2 + (M : ℝ)) ^ (1 : ℝ) := by
              rw [congrArg (fun y => (2 + (M : ℝ)) ^ (-C) * y) (Real.rpow_one _).symm]
          _ = (2 + (M : ℝ)) ^ (-C + 1) := (Real.rpow_add hBM (-C) 1).symm
          _ = (2 + (M : ℝ)) ^ (-(2 * (C0 + 1))) := by
              congr 1
              dsimp [C]
              ring
      have hTB_le : (2 + (M : ℝ)) ^ (-C) * (2 + (M : ℝ)) ≤ 2 * |t| := by
        rw [hδ_eq]
        exact hδ_le
      have hT_nonneg : 0 ≤ (2 + (M : ℝ)) ^ (-C) := Real.rpow_nonneg hBM.le _
      have hT2 : (2 + (M : ℝ)) ^ (-C) * 2 ≤
          (2 + (M : ℝ)) ^ (-C) * (2 + (M : ℝ)) :=
        mul_le_mul_of_nonneg_left hB2 hT_nonneg
      linarith
    · have hT1 : (2 + (M : ℝ)) ^ (-C) ≤ 1 := by
        apply Real.rpow_le_one_of_one_le_of_nonpos hB1
        dsimp [C]
        linarith
      have hgt : (1 : ℝ) < |t| := lt_of_not_ge ht1
      linarith
  refine ⟨?_, ?_⟩
  · simpa [t] using hlog_low
  · exact hprod_low

/-- **Exponential separation** (Powers.tex §4.1). For fixed multiplicatively independent
`a, b ≥ 2` and `C₀ > 0` there is `C₁ > 0` such that, for `N ≥ 2`, distinct integer pairs
`(p₁, q₁) ≠ (p₂, q₂)` with `|pᵢ|, |qᵢ| ≤ C₀ N` and `|qᵢ log b - pᵢ log a| ≤ C₀` have
`exp (q₁ log b - p₁ log a)` and `exp (q₂ log b - p₂ log a)` at distance at least
`N ^ (-C₁)`. -/
theorem exp_separation (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hind : MultiplicativelyIndependent a b)
    (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (N : ℝ), 2 ≤ N →
      ∀ (p₁ q₁ p₂ q₂ : ℤ),
        (p₁, q₁) ≠ (p₂, q₂) →
        |(p₁ : ℝ)| ≤ C₀ * N → |(q₁ : ℝ)| ≤ C₀ * N →
        |(p₂ : ℝ)| ≤ C₀ * N → |(q₂ : ℝ)| ≤ C₀ * N →
        |(q₁ : ℝ) * Real.log (b : ℝ) - (p₁ : ℝ) * Real.log (a : ℝ)| ≤ C₀ →
        |(q₂ : ℝ) * Real.log (b : ℝ) - (p₂ : ℝ) * Real.log (a : ℝ)| ≤ C₀ →
        N ^ (-C₁) ≤
          |Real.exp ((q₁ : ℝ) * Real.log (b : ℝ) - (p₁ : ℝ) * Real.log (a : ℝ)) -
            Real.exp ((q₂ : ℝ) * Real.log (b : ℝ) - (p₂ : ℝ) * Real.log (a : ℝ))| := by
  obtain ⟨C₂, hC₂pos, htwo⟩ := two_log_lower_bound a b ha hb hind
  have hlog2pos : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
  let K : ℝ := 2 * C₀ + 2
  have hKpos : 0 < K := by dsimp [K]; linarith
  have hKgt1 : 1 < K := by dsimp [K]; linarith
  have hlogKpos : 0 < Real.log K := Real.log_pos hKgt1
  let D : ℝ := C₂ * Real.log K / Real.log 2
  have hDnonneg : 0 ≤ D := by
    dsimp [D]
    positivity
  have hEpos : 0 < 3 * C₀ / Real.log (2 : ℝ) := div_pos (by positivity) hlog2pos
  let C₁ : ℝ := C₂ + D + 3 * C₀ / Real.log (2 : ℝ)
  have hC₁pos : 0 < C₁ := by
    dsimp [C₁]
    linarith
  refine ⟨C₁, hC₁pos, ?_⟩
  intro N hN p₁ q₁ p₂ q₂ hpair hp1 hq1 hp2 hq2 hz1 hz2
  have hNnonneg : 0 ≤ N := by linarith
  let P : ℤ := p₁ - p₂
  let Q : ℤ := q₁ - q₂
  have hnotPQ : P ≠ 0 ∨ Q ≠ 0 := by
    by_contra h
    push Not at h
    apply hpair
    have hp_eq : p₁ = p₂ := sub_eq_zero.mp (by simpa [P] using h.1)
    have hq_eq : q₁ = q₂ := sub_eq_zero.mp (by simpa [Q] using h.2)
    rw [hp_eq, hq_eq]
  have hPcast : (P : ℝ) = (p₁ : ℝ) - (p₂ : ℝ) := by
    dsimp [P]
    push_cast
    ring
  have hQcast : (Q : ℝ) = (q₁ : ℝ) - (q₂ : ℝ) := by
    dsimp [Q]
    push_cast
    ring
  have hP_le : |(P : ℝ)| ≤ 2 * C₀ * N := by
    calc |(P : ℝ)| = |(p₁ : ℝ) - (p₂ : ℝ)| := by rw [hPcast]
      _ ≤ |(p₁ : ℝ)| + |(p₂ : ℝ)| := abs_sub _ _
      _ ≤ C₀ * N + C₀ * N := add_le_add hp1 hp2
      _ = 2 * C₀ * N := by ring
  have hQ_le : |(Q : ℝ)| ≤ 2 * C₀ * N := by
    calc |(Q : ℝ)| = |(q₁ : ℝ) - (q₂ : ℝ)| := by rw [hQcast]
      _ ≤ |(q₁ : ℝ)| + |(q₂ : ℝ)| := abs_sub _ _
      _ ≤ C₀ * N + C₀ * N := add_le_add hq1 hq2
      _ = 2 * C₀ * N := by ring
  let M : ℕ := ⌈2 * C₀ * N⌉₊
  have hMge : 2 * C₀ * N ≤ (M : ℝ) := by
    simpa [M] using Nat.le_ceil (2 * C₀ * N)
  have hMlt : (M : ℝ) < 2 * C₀ * N + 1 := by
    simpa [M] using Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * C₀ * N by positivity)
  have hPM : |(P : ℝ)| ≤ (M : ℝ) := le_trans hP_le hMge
  have hQM : |(Q : ℝ)| ≤ (M : ℝ) := le_trans hQ_le hMge
  let u : ℝ := (P : ℝ) * Real.log (a : ℝ) - (Q : ℝ) * Real.log (b : ℝ)
  have hu_low : (2 + (M : ℝ)) ^ (-C₂) ≤ |u| := by
    simpa [u] using (htwo P Q M hnotPQ hPM hQM).1
  have hM_bound : 2 + (M : ℝ) ≤ K * N := by
    dsimp [K]
    nlinarith [hMlt, hN]
  have hBpos : 0 < 2 + (M : ℝ) := by
    have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    linarith
  have hKN_low : (K * N) ^ (-C₂) ≤ (2 + (M : ℝ)) ^ (-C₂) := by
    apply Real.rpow_le_rpow_of_nonpos hBpos hM_bound
    linarith
  have h2D_eq : (2 : ℝ) ^ (-D) = K ^ (-C₂) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hKpos]
    congr 1
    dsimp [D]
    have hlog2ne : Real.log (2 : ℝ) ≠ 0 := ne_of_gt hlog2pos
    field_simp [hlog2ne]
  have hND_le : N ^ (-D) ≤ K ^ (-C₂) := by
    rw [← h2D_eq]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) hN (by linarith)
  have hN_u_low : N ^ (-(C₂ + D)) ≤ |u| := by
    have hKN_eq : (K * N) ^ (-C₂) = K ^ (-C₂) * N ^ (-C₂) :=
      Real.mul_rpow hKpos.le hNnonneg
    have hND_mul : N ^ (-(C₂ + D)) = N ^ (-C₂) * N ^ (-D) := by
      rw [show -(C₂ + D) = -C₂ + -D by ring, Real.rpow_add (by linarith)]
    have hmono : N ^ (-C₂) * N ^ (-D) ≤ N ^ (-C₂) * K ^ (-C₂) :=
      mul_le_mul_of_nonneg_left hND_le (Real.rpow_nonneg hNnonneg _)
    calc N ^ (-(C₂ + D)) = N ^ (-C₂) * N ^ (-D) := hND_mul
      _ ≤ N ^ (-C₂) * K ^ (-C₂) := hmono
      _ = K ^ (-C₂) * N ^ (-C₂) := by ring
      _ = (K * N) ^ (-C₂) := hKN_eq.symm
      _ ≤ (2 + (M : ℝ)) ^ (-C₂) := hKN_low
      _ ≤ |u| := hu_low
  let z₁ : ℝ := (q₁ : ℝ) * Real.log (b : ℝ) - (p₁ : ℝ) * Real.log (a : ℝ)
  let z₂ : ℝ := (q₂ : ℝ) * Real.log (b : ℝ) - (p₂ : ℝ) * Real.log (a : ℝ)
  have hz1' : |z₁| ≤ C₀ := by simpa [z₁] using hz1
  have hz2' : |z₂| ≤ C₀ := by simpa [z₂] using hz2
  have hz_sub : z₁ - z₂ = -u := by
    dsimp [z₁, z₂, u, P, Q]
    push_cast
    ring
  have hz_diff_bound : |z₁ - z₂| ≤ 2 * C₀ := by
    calc |z₁ - z₂| ≤ |z₁| + |z₂| := abs_sub _ _
      _ ≤ C₀ + C₀ := add_le_add hz1' hz2'
      _ = 2 * C₀ := by ring
  have hz_diff_low : N ^ (-(C₂ + D)) ≤ |z₁ - z₂| := by
    rw [hz_sub, abs_neg]
    exact hN_u_low
  have hdist_low : Real.exp (-3 * C₀) * |z₁ - z₂| ≤
      |Real.exp z₁ - Real.exp z₂| := by
    have hlemma := exp_neg_mul_abs_le_abs_exp_sub_one (by positivity : 0 ≤ 2 * C₀) hz_diff_bound
    have hz2_lower : Real.exp (-C₀) ≤ Real.exp z₂ := by
      apply Real.exp_le_exp.mpr
      have := (abs_le.mp hz2').1
      linarith
    have hdist_eq : |Real.exp z₁ - Real.exp z₂| =
        Real.exp z₂ * |Real.exp (z₁ - z₂) - 1| := by
      have hz1_eq : Real.exp z₁ = Real.exp z₂ * Real.exp (z₁ - z₂) := by
        rw [← Real.exp_add]
        congr 1
        ring
      have hfac : Real.exp z₁ - Real.exp z₂ =
          Real.exp z₂ * (Real.exp (z₁ - z₂) - 1) := by
        rw [hz1_eq]
        ring
      rw [hfac, abs_mul, abs_of_pos (Real.exp_pos z₂)]
    have hexp_factor : Real.exp (-3 * C₀) = Real.exp (-C₀) * Real.exp (-(2 * C₀)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc Real.exp (-3 * C₀) * |z₁ - z₂|
        = (Real.exp (-C₀) * Real.exp (-(2 * C₀))) * |z₁ - z₂| := by rw [hexp_factor]
      _ ≤ (Real.exp z₂ * Real.exp (-(2 * C₀))) * |z₁ - z₂| := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hz2_lower (Real.exp_pos _).le)
            (abs_nonneg _)
      _ = Real.exp z₂ * (Real.exp (-(2 * C₀)) * |z₁ - z₂|) := by ring
      _ ≤ Real.exp z₂ * |Real.exp (z₁ - z₂) - 1| :=
          mul_le_mul_of_nonneg_left hlemma (Real.exp_pos z₂).le
      _ = |Real.exp z₁ - Real.exp z₂| := hdist_eq.symm
  have h2E : (2 : ℝ) ^ (-(3 * C₀ / Real.log 2)) = Real.exp (-3 * C₀) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    have hlog2ne : Real.log (2 : ℝ) ≠ 0 := ne_of_gt hlog2pos
    field_simp [hlog2ne]
  have hNE_le : N ^ (-(3 * C₀ / Real.log (2 : ℝ))) ≤ Real.exp (-3 * C₀) := by
    rw [← h2E]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) hN (by linarith)
  have hNpow_le : N ^ (-C₁) ≤
      Real.exp (-3 * C₀) * N ^ (-(C₂ + D)) := by
    have hsplit : N ^ (-C₁) = N ^ (-(C₂ + D)) * N ^ (-(3 * C₀ / Real.log 2)) := by
      rw [show -C₁ = -(C₂ + D) + -(3 * C₀ / Real.log 2) by dsimp [C₁]; ring,
        Real.rpow_add (by linarith)]
    rw [hsplit]
    calc N ^ (-(C₂ + D)) * N ^ (-(3 * C₀ / Real.log 2))
        ≤ N ^ (-(C₂ + D)) * Real.exp (-3 * C₀) :=
          mul_le_mul_of_nonneg_left hNE_le (Real.rpow_nonneg hNnonneg _)
      _ = Real.exp (-3 * C₀) * N ^ (-(C₂ + D)) := by ring
  calc N ^ (-C₁) ≤ Real.exp (-3 * C₀) * N ^ (-(C₂ + D)) := hNpow_le
    _ ≤ Real.exp (-3 * C₀) * |z₁ - z₂| :=
        mul_le_mul_of_nonneg_left hz_diff_low (Real.exp_pos _).le
    _ ≤ |Real.exp z₁ - Real.exp z₂| := hdist_low
    _ = |Real.exp ((q₁ : ℝ) * Real.log (b : ℝ) - (p₁ : ℝ) * Real.log (a : ℝ)) -
          Real.exp ((q₂ : ℝ) * Real.log (b : ℝ) - (p₂ : ℝ) * Real.log (a : ℝ))| := by
        rfl

end Erdos124.External
