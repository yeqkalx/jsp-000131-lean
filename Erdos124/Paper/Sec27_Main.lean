import Erdos124.Paper.Sec27_Bases

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Main

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Bases

/-!
# Consequences of the verified base seeds

`Sec27_Bases.lean` collects 1512 base certificates for `k = 1` and 227 for `k = 2`.  Each of them
proves Erdős 124 for the cutoff `k` for every tuple `D ⊇ D₀` satisfying the capacity inequality
`Y · (σ(D) − 1) ≥ B_D(k) + 2·E − 1`.  This file removes the capacity hypothesis in the form that
matters in practice.

For `k = 1` the weight of the row of `d` is `d / (d − 1) = 1 + 1 / (d − 1)`, so the total weight
is **exactly** `B_D(1) = |D| + σ(D)` (`sum_weight_eq`).  The capacity inequality therefore becomes
an explicit inequality in `|D|` and `σ(D)` only, uniformly over the whole list of certificates:

* `erdos124_k1_of_bases_auto` — every `D` containing one of the 1512 verified bases and satisfying
  `|D| + σ(D) + 2·2594 − 1 ≤ 2²⁴·(σ(D) − 1)` satisfies Erdős 124 for `k = 1`;
* `erdos124_k1_of_bases_concrete` — the same with the simpler hypotheses `|D| ≤ 10000` and
  `σ(D) ≥ 1 + 1/1000`;
* `erdos124_k1_of_345` and the four other three-element bases — the same with a concrete
  containment hypothesis such as `D ⊇ {3, 4, 5}`;
* `erdos124_k2_of_bases_concrete` — the `k = 2` analogue for the 227 verified `k = 2` bases.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

/-- The `k = 1` weight of the row of `d ≥ 3` is `1 + 1 / (d − 1)`. -/
lemma term_eq {d : ℕ} (hd : 3 ≤ d) :
    (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 1 + (d - 1 : ℚ)⁻¹ := by
  rw [pow_one]
  have hpos : (0 : ℚ) < (d : ℚ) - 1 := by
    have : (3 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    linarith
  field_simp
  ring

/-- The total `k = 1` weight of a tuple is exactly `|D| + σ(D)`. -/
lemma sum_weight_eq {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d) :
    (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) = (D.card : ℚ) + ∑ d ∈ D, (d - 1 : ℚ)⁻¹ := by
  calc (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹)
      = ∑ d ∈ D, (1 + (d - 1 : ℚ)⁻¹) := Finset.sum_congr rfl fun d hd ↦ term_eq (hD d hd)
    _ = (∑ _d ∈ D, (1 : ℚ)) + ∑ d ∈ D, (d - 1 : ℚ)⁻¹ := Finset.sum_add_distrib
    _ = (D.card : ℚ) + ∑ d ∈ D, (d - 1 : ℚ)⁻¹ := by simp [Finset.sum_const, nsmul_eq_mul]

/-- For `3 ≤ d ≤ 21` the `k = 2` weight `d ^ 2 / (d − 1)` is at most `441 / 20`. -/
lemma weight2_le {d : ℕ} (hd : 3 ≤ d) (hd' : d ≤ 21) :
    (d ^ 2 : ℚ) * (d - 1 : ℚ)⁻¹ ≤ 441 / 20 := by
  have hpos : (0 : ℚ) < (d : ℚ) - 1 := by
    have : (3 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    linarith
  interval_cases d <;> norm_num

/-- For `k = 2` and elements at most `21` the total weight is at most `(441/20)·|D|`. -/
lemma sum_weight2_le {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d) (hmax : ∀ d ∈ D, d ≤ 21) :
    (∑ d ∈ D, (d ^ 2 : ℚ) * (d - 1 : ℚ)⁻¹) ≤ (441 / 20 : ℚ) * D.card := by
  calc (∑ d ∈ D, (d ^ 2 : ℚ) * (d - 1 : ℚ)⁻¹)
      ≤ ∑ _d ∈ D, (441 / 20 : ℚ) := Finset.sum_le_sum fun d hd ↦ weight2_le (hD d hd) (hmax d hd)
    _ = (441 / 20 : ℚ) * D.card := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 40000000 in
/-- Uniform bounds on the data of the `k = 1` certificates: edge at most `2594`, cap at least
`2 ^ 24`. -/
lemma baseList_bounds : ∀ c ∈ baseList, c.E ≤ 2594 ∧ 16777216 ≤ c.Y := by decide

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 40000000 in
/-- Uniform bounds on the data of the `k = 2` certificates. -/
lemma baseListK2_bounds : ∀ c ∈ baseListK2, c.E ≤ 7455 ∧ 16777216 ≤ c.Y := by decide

/-- **Erdős 124 (`k = 1`) from a base certificate, with the capacity hypothesis written in terms
of `|D|` and `σ(D)` only.**  If `D` contains one of the 1512 verified bases, then
`|D| + σ(D) + 2·2594 − 1 ≤ 2²⁴·(σ(D) − 1)` suffices. -/
theorem erdos124_k1_of_bases_auto {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hsub : ∃ c ∈ baseList, c.D₀ ⊆ D)
    (hcap : (D.card : ℚ) + (∑ d ∈ D, (d - 1 : ℚ)⁻¹) + 2 * (2594 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  obtain ⟨c, hmem, hcD⟩ := hsub
  obtain ⟨hE, hY⟩ := baseList_bounds c hmem
  refine erdos124_of_bases hD hσ ⟨c, hmem, hcD, ?_⟩
  have hE' : (c.E : ℚ) ≤ 2594 := by exact_mod_cast hE
  have hY' : (16777216 : ℚ) ≤ (c.Y : ℚ) := by exact_mod_cast hY
  have hB := sum_weight_eq hD
  have hpos : (0 : ℚ) ≤ (∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1 := by linarith
  calc (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (c.E : ℚ) - 1
      ≤ (D.card : ℚ) + (∑ d ∈ D, (d - 1 : ℚ)⁻¹) + 2 * (2594 : ℚ) - 1 := by linarith
    _ ≤ (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1) := hcap
    _ ≤ (c.Y : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1) := mul_le_mul_of_nonneg_right hY' hpos

/-- **Erdős 124 (`k = 1`) for every tuple of at most `10000` elements with `σ(D) ≥ 1 + 1/1000`
containing one of the 1512 verified bases.**  This is an unconditional statement about an infinite
family of tuples. -/
theorem erdos124_k1_of_bases_concrete {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hcard : D.card ≤ 10000) (hσ : 1 + 1 / 1000 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hsub : ∃ c ∈ baseList, c.D₀ ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_k1_of_bases_auto hD (by linarith) hsub ?_
  have h1 : (D.card : ℚ) ≤ 10000 := by exact_mod_cast hcard
  linarith

/-- The same statement with the concrete containment hypothesis `D ⊇ {3, 4, 5}`. -/
theorem erdos124_k1_of_345 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d) (hcard : D.card ≤ 10000)
    (hσ : 1 + 1 / 1000 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹) (hsub : ({3, 4, 5} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  erdos124_k1_of_bases_concrete hD hcard hσ ⟨cert345, by decide, hsub⟩

/-- The same statement with the concrete containment hypothesis `D ⊇ {3, 4, 6}`. -/
theorem erdos124_k1_of_346 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d) (hcard : D.card ≤ 10000)
    (hσ : 1 + 1 / 1000 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹) (hsub : ({3, 4, 6} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  erdos124_k1_of_bases_concrete hD hcard hσ ⟨cert346, by decide, hsub⟩

/-- The same statement with the concrete containment hypothesis `D ⊇ {3, 4, 7}`. -/
theorem erdos124_k1_of_347 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d) (hcard : D.card ≤ 10000)
    (hσ : 1 + 1 / 1000 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹) (hsub : ({3, 4, 7} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  erdos124_k1_of_bases_concrete hD hcard hσ ⟨cert347, by decide, hsub⟩

/-- The same statement with the concrete containment hypothesis `D ⊇ {3, 4, 8}`. -/
theorem erdos124_k1_of_348 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d) (hcard : D.card ≤ 10000)
    (hσ : 1 + 1 / 1000 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹) (hsub : ({3, 4, 8} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  erdos124_k1_of_bases_concrete hD hcard hσ ⟨cert348, by decide, hsub⟩

/-- The same statement with the concrete containment hypothesis `D ⊇ {3, 5, 6}`. -/
theorem erdos124_k1_of_356 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d) (hcard : D.card ≤ 10000)
    (hσ : 1 + 1 / 1000 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹) (hsub : ({3, 5, 6} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  erdos124_k1_of_bases_concrete hD hcard hσ ⟨cert356, by decide, hsub⟩

/-- **Erdős 124 (`k = 2`) from a base certificate, with the capacity hypothesis reduced to the
size of the tuple** (for tuples with elements at most `21`). -/
theorem erdos124_k2_of_bases_auto {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hmax : ∀ d ∈ D, d ≤ 21) (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hsub : ∃ c ∈ baseListK2, c.D₀ ⊆ D)
    (hcap : (441 / 20 : ℚ) * D.card + 2 * (7455 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 2 := by
  obtain ⟨c, hmem, hcD⟩ := hsub
  obtain ⟨hE, hY⟩ := baseListK2_bounds c hmem
  refine erdos124_of_bases_k2 hD hσ ⟨c, hmem, hcD, ?_⟩
  have hE' : (c.E : ℚ) ≤ 7455 := by exact_mod_cast hE
  have hY' : (16777216 : ℚ) ≤ (c.Y : ℚ) := by exact_mod_cast hY
  have hB := sum_weight2_le hD hmax
  have hpos : (0 : ℚ) ≤ (∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1 := by linarith
  calc (∑ d ∈ D, (d ^ 2 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (c.E : ℚ) - 1
      ≤ (441 / 20 : ℚ) * D.card + 2 * (7455 : ℚ) - 1 := by linarith
    _ ≤ (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1) := hcap
    _ ≤ (c.Y : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1) := mul_le_mul_of_nonneg_right hY' hpos

/-- **Erdős 124 (`k = 2`) for every tuple of at most `1000` elements, all at most `21`, with
`σ(D) ≥ 1 + 1/400`, containing one of the 227 verified `k = 2` bases.** -/
theorem erdos124_k2_of_bases_concrete {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hmax : ∀ d ∈ D, d ≤ 21) (hcard : D.card ≤ 1000)
    (hσ : 1 + 1 / 400 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hsub : ∃ c ∈ baseListK2, c.D₀ ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 2 := by
  refine erdos124_k2_of_bases_auto hD hmax (by linarith) hsub ?_
  have h1 : (D.card : ℚ) ≤ 1000 := by exact_mod_cast hcard
  have h2 : (1 / 400 : ℚ) ≤ (∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1 := by linarith
  have h3 : (36959 : ℚ) ≤ (16777216 : ℚ) * (1 / 400) := by norm_num
  have h4 : (16777216 : ℚ) * (1 / 400) ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1) :=
    mul_le_mul_of_nonneg_left h2 (by norm_num)
  linarith

/-- The same statement with the concrete containment hypothesis `D ⊇ {3, 4, 5, 7}` (the `k = 2`
base with the smallest edge). -/
theorem erdos124_k2_of_3457 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d) (hmax : ∀ d ∈ D, d ≤ 21)
    (hcard : D.card ≤ 1000) (hσ : 1 + 1 / 400 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hsub : ({3, 4, 5, 7} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 2 :=
  erdos124_k2_of_bases_concrete hD hmax hcard hσ ⟨cert3457K2, by decide, hsub⟩

/-- The same statement with the concrete containment hypothesis `D ⊇ {3, 4, 5, 6}`. -/
theorem erdos124_k2_of_3456 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d) (hmax : ∀ d ∈ D, d ≤ 21)
    (hcard : D.card ≤ 1000) (hσ : 1 + 1 / 400 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hsub : ({3, 4, 5, 6} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 2 :=
  erdos124_k2_of_bases_concrete hD hmax hcard hσ ⟨cert3456K2, by decide, hsub⟩

end Erdos124.Paper.Main
