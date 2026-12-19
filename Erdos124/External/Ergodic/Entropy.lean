/-
Copyright (c) upstream FractalGeometry contributors.
Portions adapted for Erdos124 from sascha2718/lean-fractal-geometry
(commit 2f3f2589cf364811ba240b2195a583cd2228f870), Apache-2.0.
See LICENSE and NOTICE in this directory.
-/
import Mathlib

/-!
# Finite Shannon entropy, conditional entropy, chain rule and log-sum inequality

This module ports the finite Shannon entropy results of
`FractalGeometry/Entropy/Finite.lean` and the entropy subadditivity result of
`BoxLike/Entropy.lean`, and adds:

* `kl_nonneg` and `log_sum_inequality` (the finite log-sum inequality);
* `condEntropy`, `condEntropySnd`, and the entropy chain rules
  `finiteEntropy_eq_entropy_fst_add_condEntropy`,
  `finiteEntropy_eq_entropy_snd_add_condEntropySnd` and
  `chain_rule_three`;
* conditional-entropy nonnegativity and the fibre entropy-loss estimate.

All results allow zero probabilities and make no positivity assumptions beyond
nonnegativity and the support compatibility needed for `log(x / y)`.
-/

noncomputable section
open Classical
open scoped BigOperators

namespace Erdos124.External.Ergodic

/-! ## Finite Shannon entropy -/

/-- Shannon entropy in nats of a finite real vector. Zero entries contribute `0`. -/
def finiteEntropy {A : Type*} [Fintype A] (p : A → ℝ) : ℝ :=
  ∑ a, Real.negMulLog (p a)

/-- Mass of the fibre of `T` over `b`. -/
def fibreMass {A B : Type*} [Fintype A] (T : A → B) (p : A → ℝ) (b : B) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a ↦ T a = b), p a

private theorem negMulLog_tangent {p q M : ℝ} (hp : 0 ≤ p) (hq : 0 < q)
    (hM : 0 < M) :
    Real.negMulLog p ≤ -p * Real.log q + p * Real.log M + q / M - p := by
  rcases eq_or_lt_of_le hp with hp0 | hp
  · subst p
    simpa using (div_nonneg hq.le hM.le)
  have h := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos hq (mul_pos hM hp))) hp.le
  rw [Real.log_div (ne_of_gt hq) (ne_of_gt (mul_pos hM hp)),
    Real.log_mul (ne_of_gt hM) (ne_of_gt hp)] at h
  have he : p * (q / (M * p) - 1) = q / M - p := by field_simp
  rw [he] at h
  simp only [Real.negMulLog_def]
  linarith

theorem entropy_sum_le_mass_log_card {A : Type*} (s : Finset A) (p : A → ℝ)
    (hp : ∀ a ∈ s, 0 ≤ p a) {M : ℝ} (hM : 0 < M) (hcard : (s.card : ℝ) ≤ M) :
    ∑ a ∈ s, Real.negMulLog (p a) ≤
      Real.negMulLog (∑ a ∈ s, p a) + (∑ a ∈ s, p a) * Real.log M := by
  let q := ∑ a ∈ s, p a
  have hq : 0 ≤ q := Finset.sum_nonneg hp
  rcases eq_or_lt_of_le hq with hq0 | hq
  · have hz : ∀ a ∈ s, p a = 0 := by
      exact (Finset.sum_eq_zero_iff_of_nonneg hp).mp hq0.symm
    have he : (∑ a ∈ s, Real.negMulLog (p a)) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      simp [hz a ha]
    rw [he]
    change 0 ≤ Real.negMulLog q + q * Real.log M
    rw [← hq0]
    simp
  · have hb := Finset.sum_le_sum fun a ha ↦ negMulLog_tangent (hp a ha) hq hM
    have he : (∑ a ∈ s, (-p a * Real.log q + p a * Real.log M + q / M - p a)) =
        -q * Real.log q + q * Real.log M + (s.card : ℝ) * (q / M) - q := by
      simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul,
        Finset.sum_neg_distrib, q]
    rw [he] at hb
    have hc : (s.card : ℝ) * (q / M) ≤ q := by
      calc
        _ ≤ M * (q / M) := mul_le_mul_of_nonneg_right hcard (div_nonneg hq.le hM.le)
        _ = q := by field_simp
    change _ ≤ Real.negMulLog q + q * Real.log M
    simp only [Real.negMulLog_def] at hb ⊢
    linarith

theorem entropy_loss_le_log_fibre {A B : Type*} [Fintype A] [Fintype B]
    (T : A → B) (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (hsum : ∑ a, p a = 1)
    {M : ℕ} (hM : 0 < M)
    (hcard : ∀ b, (Finset.univ.filter (fun a ↦ T a = b)).card ≤ M) :
    finiteEntropy p - Real.log M ≤ finiteEntropy (fibreMass T p) := by
  have hf (f : A → ℝ) :
      ∑ b, ∑ a ∈ Finset.univ.filter (fun a ↦ T a = b), f a = ∑ a, f a := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun b _ ↦
    entropy_sum_le_mass_log_card (M := (M : ℝ)) (Finset.univ.filter (fun a ↦ T a = b)) p
      (fun a _ ↦ hp a) (by exact_mod_cast hM) (by exact_mod_cast hcard b))
  rw [hf] at hb
  simp only [Finset.sum_add_distrib, ← Finset.sum_mul, hf, hsum, one_mul] at hb
  change finiteEntropy p ≤ finiteEntropy (fibreMass T p) + Real.log (M : ℝ) at hb
  linarith

/-- Subadditivity of Shannon entropy for the two marginals of a pair distribution. -/
theorem sum_negMulLog_le_add {A B : Type*} [Fintype A] [Fintype B] {p : A → B → ℝ}
    {p₁ : A → ℝ} {p₂ : B → ℝ} (hp : ∀ a b, 0 ≤ p a b) (h₁ : ∀ a, ∑ b, p a b = p₁ a)
    (h₂ : ∀ b, ∑ a, p a b = p₂ b) (hsum : ∑ a, p₁ a = 1) :
    ∑ a, ∑ b, Real.negMulLog (p a b)
      ≤ ∑ a, Real.negMulLog (p₁ a) + ∑ b, Real.negMulLog (p₂ b) := by
  have key : ∀ a b, Real.negMulLog (p a b)
      ≤ -(p a b * Real.log (p₁ a)) - p a b * Real.log (p₂ b) + (p₁ a * p₂ b - p a b) := by
    intro a b
    have h1 : p a b ≤ p₁ a := h₁ a ▸
      Finset.single_le_sum (f := fun b => p a b) (fun b _ => hp a b) (Finset.mem_univ b)
    have h2 : p a b ≤ p₂ b := h₂ b ▸
      Finset.single_le_sum (f := fun a => p a b) (fun a _ => hp a b) (Finset.mem_univ a)
    rcases (hp a b).eq_or_lt with h | h
    · rw [← h] at h1 h2
      rw [← h]
      simpa using mul_nonneg h1 h2
    · have h1' : 0 < p₁ a := h.trans_le h1
      have h2' : 0 < p₂ b := h.trans_le h2
      have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos h1' h2') h)
      rw [Real.log_div (mul_pos h1' h2').ne' h.ne', Real.log_mul h1'.ne' h2'.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog h.le
      have e : p a b * (p₁ a * p₂ b / p a b - 1) = p₁ a * p₂ b - p a b := by
        field_simp
      rw [e] at hmul
      rw [Real.negMulLog]
      linarith
  have e0 : ∑ a, ∑ b, p a b = 1 := by simp_rw [h₁]; exact hsum
  have e1 : ∑ a, ∑ b, p a b * Real.log (p₁ a) = ∑ a, p₁ a * Real.log (p₁ a) :=
    Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_mul, h₁]
  have e2 : ∑ a, ∑ b, p a b * Real.log (p₂ b) = ∑ b, p₂ b * Real.log (p₂ b) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => by rw [← Finset.sum_mul, h₂]
  have hsum' : ∑ b, p₂ b = 1 := by
    rw [← e0, Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => (h₂ b).symm
  have e3 : ∑ a, ∑ b, p₁ a * p₂ b = 1 := by
    rw [← Finset.sum_mul_sum, hsum, hsum', mul_one]
  calc ∑ a, ∑ b, Real.negMulLog (p a b)
      ≤ ∑ a, ∑ b, (-(p a b * Real.log (p₁ a)) - p a b * Real.log (p₂ b)
          + (p₁ a * p₂ b - p a b)) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => key a b
    _ = ∑ a, Real.negMulLog (p₁ a) + ∑ b, Real.negMulLog (p₂ b) := by
        simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib, Finset.sum_add_distrib,
          Finset.sum_sub_distrib, e0, e1, e2, e3]
        ring

/-! ## Log-sum inequality -/

/-- Gibbs inequality: for probability vectors `a` and `b` whose support satisfies
`a i > 0 → b i > 0`, the relative entropy `∑ a_i log(a_i / b_i)` is nonnegative. -/
theorem kl_nonneg {ι : Type*} (s : Finset ι) {a b : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hsum_a : ∑ i ∈ s, a i = 1) (hsum_b : ∑ i ∈ s, b i = 1)
    (hab : ∀ i ∈ s, 0 < a i → 0 < b i) :
    0 ≤ ∑ i ∈ s, a i * Real.log (a i / b i) := by
  have hterm : ∀ i ∈ s, a i - b i ≤ a i * Real.log (a i / b i) := by
    intro i hi
    rcases (ha i hi).eq_or_lt with h0 | hpos
    · rw [← h0]
      simp only [zero_mul]
      linarith [hb i hi]
    · have hbpos : 0 < b i := hab i hi hpos
      have ht := Real.log_le_sub_one_of_pos (div_pos hbpos hpos)
      have hmul := mul_le_mul_of_nonneg_left ht hpos.le
      have hlog : Real.log (a i / b i) = -Real.log (b i / a i) := by
        rw [Real.log_div hpos.ne' hbpos.ne', Real.log_div hbpos.ne' hpos.ne']
        ring
      have he : a i * (b i / a i - 1) = b i - a i := by field_simp
      rw [hlog]
      nlinarith
  have hsum_diff : ∑ i ∈ s, (a i - b i) = 0 := by
    rw [Finset.sum_sub_distrib, hsum_a, hsum_b, sub_self]
  calc (0 : ℝ) = ∑ i ∈ s, (a i - b i) := hsum_diff.symm
    _ ≤ ∑ i ∈ s, a i * Real.log (a i / b i) := Finset.sum_le_sum hterm

/-- The finite log-sum inequality: for nonnegative vectors `x, y` with positive total
masses and `x i > 0 → y i > 0`,
`(∑ x) log((∑ x)/(∑ y)) ≤ ∑ x_i log(x_i / y_i)`. -/
theorem log_sum_inequality {ι : Type*} (s : Finset ι) {x y : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i)
    (hxy : ∀ i ∈ s, 0 < x i → 0 < y i)
    (hX : 0 < ∑ i ∈ s, x i) (hY : 0 < ∑ i ∈ s, y i) :
    (∑ i ∈ s, x i) * Real.log ((∑ i ∈ s, x i) / (∑ i ∈ s, y i)) ≤
      ∑ i ∈ s, x i * Real.log (x i / y i) := by
  set X := ∑ i ∈ s, x i
  set Y := ∑ i ∈ s, y i
  have ha : ∀ i ∈ s, 0 ≤ x i / X := fun i hi => div_nonneg (hx i hi) hX.le
  have hb : ∀ i ∈ s, 0 ≤ y i / Y := fun i hi => div_nonneg (hy i hi) hY.le
  have hsum_a : ∑ i ∈ s, x i / X = 1 := by
    rw [← Finset.sum_div]; exact div_self hX.ne'
  have hsum_b : ∑ i ∈ s, y i / Y = 1 := by
    rw [← Finset.sum_div]; exact div_self hY.ne'
  have hab : ∀ i ∈ s, 0 < x i / X → 0 < y i / Y := by
    intro i hi hpos
    have hxpos : 0 < x i := by
      by_contra hle
      have hle' : x i ≤ 0 := le_of_not_gt hle
      have hle'' : x i / X ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle' hX.le
      linarith
    exact div_pos (hxy i hi hxpos) hY
  have hkl := kl_nonneg s ha hb hsum_a hsum_b hab
  have hterm : ∀ i ∈ s,
      X * ((x i / X) * Real.log ((x i / X) / (y i / Y)))
        = x i * Real.log (x i / y i) - x i * Real.log (X / Y) := by
    intro i hi
    by_cases hxi : x i = 0
    · simp [hxi]
    · have hxpos : 0 < x i := lt_of_le_of_ne (hx i hi) (Ne.symm hxi)
      have hypos : 0 < y i := hxy i hi hxpos
      have hratio : (x i / X) / (y i / Y) = (x i / y i) / (X / Y) := by field_simp
      rw [hratio, Real.log_div (div_pos hxpos hypos).ne' (div_pos hX hY).ne']
      field_simp [hX.ne']
  have hmul : X * (∑ i ∈ s, (x i / X) * Real.log ((x i / X) / (y i / Y)))
      = (∑ i ∈ s, x i * Real.log (x i / y i)) - X * Real.log (X / Y) := by
    rw [Finset.mul_sum, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    have hlast : ∑ i ∈ s, x i * Real.log (X / Y) = X * Real.log (X / Y) := by
      rw [← Finset.sum_mul]
    rw [hlast]
  have hnonneg : 0 ≤ X * (∑ i ∈ s, (x i / X) * Real.log ((x i / X) / (y i / Y))) :=
    mul_nonneg hX.le hkl
  linarith

/-- Fintype wrapper for the finite log-sum inequality. -/
theorem log_sum_inequality_fintype {ι : Type*} [Fintype ι] {x y : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hxy : ∀ i, 0 < x i → 0 < y i)
    (hX : 0 < ∑ i, x i) (hY : 0 < ∑ i, y i) :
    (∑ i, x i) * Real.log ((∑ i, x i) / (∑ i, y i)) ≤
      ∑ i, x i * Real.log (x i / y i) :=
  log_sum_inequality Finset.univ (fun i _ => hx i) (fun i _ => hy i)
    (fun i _ => hxy i) hX hY

/-- Alternate spelling of the log-sum inequality. -/
theorem logSumInequality {ι : Type*} (s : Finset ι) {x y : ι → ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i)
    (hxy : ∀ i ∈ s, 0 < x i → 0 < y i)
    (hX : 0 < ∑ i ∈ s, x i) (hY : 0 < ∑ i ∈ s, y i) :
    (∑ i ∈ s, x i) * Real.log ((∑ i ∈ s, x i) / (∑ i ∈ s, y i)) ≤
      ∑ i ∈ s, x i * Real.log (x i / y i) :=
  log_sum_inequality s hx hy hxy hX hY

/-! ## Conditional entropy and the chain rule -/

/-- Marginal on the first coordinate of a joint finite distribution. -/
def marginalFst {A B : Type*} [Fintype B] (p : A × B → ℝ) : A → ℝ :=
  fun a => ∑ b, p (a, b)

/-- Marginal on the second coordinate of a joint finite distribution. -/
def marginalSnd {A B : Type*} [Fintype A] (p : A × B → ℝ) : B → ℝ :=
  fun b => ∑ a, p (a, b)

/-- Conditional entropy `H(B | A)` of a joint real array `p(a,b)`, defined as
`H(A,B) - H(A)`. This coincides with the usual fibre formula (see
`condEntropy_eq_fibre_formula`) and makes zero probabilities harmless. -/
def condEntropy {A B : Type*} [Fintype A] [Fintype B] (p : A × B → ℝ) : ℝ :=
  finiteEntropy p - finiteEntropy (marginalFst p)

/-- Conditional entropy `H(A | B) = H(A,B) - H(B)`. -/
def condEntropySnd {A B : Type*} [Fintype A] [Fintype B] (p : A × B → ℝ) : ℝ :=
  finiteEntropy p - finiteEntropy (marginalSnd p)

/-- The chain rule for two finite random variables:
`H(A,B) = H(A) + H(B | A)`. -/
theorem finiteEntropy_eq_entropy_fst_add_condEntropy {A B : Type*} [Fintype A] [Fintype B]
    (p : A × B → ℝ) :
    finiteEntropy p = finiteEntropy (marginalFst p) + condEntropy p := by
  unfold condEntropy
  ring

/-- The chain rule in the other coordinate order:
`H(A,B) = H(B) + H(A | B)`. -/
theorem finiteEntropy_eq_entropy_snd_add_condEntropySnd {A B : Type*} [Fintype A] [Fintype B]
    (p : A × B → ℝ) :
    finiteEntropy p = finiteEntropy (marginalSnd p) + condEntropySnd p := by
  unfold condEntropySnd
  ring

/-- Joint entropy is the sum of ordered conditional entropies:
`H(A,B) = H(A) + H(B | A) = H(B) + H(A | B)`. -/
theorem condEntropy_add_entropy_fst_eq_snd_add {A B : Type*} [Fintype A] [Fintype B]
    (p : A × B → ℝ) :
    finiteEntropy (marginalFst p) + condEntropy p =
      finiteEntropy (marginalSnd p) + condEntropySnd p := by
  rw [← finiteEntropy_eq_entropy_fst_add_condEntropy p,
    ← finiteEntropy_eq_entropy_snd_add_condEntropySnd p]

/-- Conditional entropy written using conditional probabilities:
`H(B | A) = ∑_{a,b : p(a) > 0} p(a,b) * (-log(p(a,b) / p(a)))`. -/
theorem condEntropy_eq_sum_negMulLog_div {A B : Type*} [Fintype A] [Fintype B]
    (p : A × B → ℝ) (hp : ∀ a b, 0 ≤ p (a, b))
    (hcompat : ∀ a b, 0 < p (a, b) → 0 < marginalFst p a) :
    condEntropy p =
      ∑ a, ∑ b, if marginalFst p a = 0 then 0
        else marginalFst p a * Real.negMulLog (p (a, b) / marginalFst p a) := by
  have hfiber : ∀ a, ∑ b, Real.negMulLog (p (a, b)) - Real.negMulLog (marginalFst p a) =
      ∑ b, if marginalFst p a = 0 then 0
        else marginalFst p a * Real.negMulLog (p (a, b) / marginalFst p a) := by
    intro a
    set q := marginalFst p a with hq
    by_cases hq0 : q = 0
    · have hzero : ∀ b, p (a, b) = 0 := by
        intro b
        have hsum0 : ∑ b', p (a, b') = 0 := by simpa [q, marginalFst] using hq0
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun b' _ => hp a b')).mp hsum0 b
          (Finset.mem_univ b)
      simp [hq0, hzero]
    · have hqpos : 0 < q :=
        lt_of_le_of_ne (Finset.sum_nonneg (fun b _ => hp a b)) (Ne.symm hq0)
      have hqsum : ∑ b, p (a, b) = q := by simp [q, marginalFst]
      have hneg_eq : ∀ x : ℝ, Real.negMulLog x = -x * Real.log x := fun x => rfl
      have hterm : ∀ b, q * Real.negMulLog (p (a, b) / q) =
          Real.negMulLog (p (a, b)) + p (a, b) * Real.log q := by
        intro b
        rcases (hp a b).eq_or_lt with hp0 | hppos
        · rw [← hp0]
          simp
        · calc q * Real.negMulLog (p (a, b) / q)
              = q * (-(p (a, b) / q) * Real.log (p (a, b) / q)) := by rw [hneg_eq]
            _ = q * (-(p (a, b) / q) *
                  (Real.log (p (a, b)) - Real.log q)) := by
                rw [Real.log_div hppos.ne' hqpos.ne']
            _ = -(p (a, b)) * Real.log (p (a, b)) + p (a, b) * Real.log q := by
                field_simp [hqpos.ne']
            _ = Real.negMulLog (p (a, b)) + p (a, b) * Real.log q := by
                rw [hneg_eq]
                ring
      calc ∑ b, Real.negMulLog (p (a, b)) - Real.negMulLog q
          = ∑ b, Real.negMulLog (p (a, b)) + q * Real.log q := by
            rw [hneg_eq q]
            ring
        _ = ∑ b, (Real.negMulLog (p (a, b)) + p (a, b) * Real.log q) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, hqsum]
        _ = ∑ b, q * Real.negMulLog (p (a, b) / q) := by
            exact Finset.sum_congr rfl fun b _ => (hterm b).symm
        _ = ∑ b, if q = 0 then 0 else q * Real.negMulLog (p (a, b) / q) := by
            simp [hq0]
  change (∑ x : A × B, Real.negMulLog (p x)) -
      (∑ a : A, Real.negMulLog (marginalFst p a)) = _
  rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => hfiber a

end Erdos124.External.Ergodic
