import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 6, 7, 21}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 6, 7, 21}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `120` entries for the `9` smallest labels of the row; the remaining
`34` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·25 − 1`; no condition is imposed on the
extra rows of `D`.  The tuple `{3, 4, 5, 6, 7, 21}` is recorded as a concrete instance.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base456721

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 6, 7, 21}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 25

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (6, 1), (7, 1), (4, 2),
   (21, 1), (5, 2), (6, 2), (7, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (6, 1), (7, 1), (4, 2),
   (21, 1), (5, 2), (6, 2), (7, 2), (4, 3),
   (5, 3), (6, 3), (4, 4), (7, 3), (21, 2),
   (5, 4), (4, 5), (6, 4), (7, 4), (5, 5),
   (4, 6), (6, 5), (21, 3), (5, 6), (4, 7),
   (7, 5), (6, 6), (4, 8), (5, 7), (7, 6),
   (21, 4), (4, 9), (6, 7), (5, 8), (7, 7),
   (4, 10), (6, 8), (5, 9), (21, 5), (4, 11),
   (7, 8), (5, 10), (6, 9)]

theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide

theorem D₀_nonempty : D₀.Nonempty := by decide

theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ 16 := by decide

theorem bound_Y : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < Y → p.2 < 16 := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ 16 ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)
  have := pow_ge p.1 h1
  unfold labelWeight at h3
  omega

theorem labelsBelow_Y : labelsBelow D₀ 1 Y =
    (D₀ ×ˢ Finset.range 16).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < Y) :=
  labelsBelow_eq_of_range bound_Y (by decide)

theorem labelsBelow_eq : labelsBelow D₀ 1 Y = lsAll.toFinset := by
  rw [labelsBelow_Y]; decide

theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ 1 Y := by
  rw [labelsBelow_eq]; decide

theorem lsU_nodup : lsU.Nodup := by decide

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 144 + 25 := by decide

def M0 : List ℕ :=
  [   19, 21, 22, 26, 28, 35, 23, 27, 29, 30,
   69, 39, 43, 31, 46, 71, 49, 50, 47, 56,
   81, 51, 53, 54, 58, 60, 85, 55, 59, 61,
   62, 87, 91, 93, 63, 262, 103, 107, 95, 110,
   156, 113, 114, 111, 120, 158, 115, 117, 118, 122,
   124, 199, 119, 123, 125, 126, 209, 179, 181, 127,
   186, 188, 213, 183]

theorem M0_ok : ∀ i ∈ Finset.range 64,
    maskSum lsU (lgetD M0 i) = i + 25 := by decide

def M1 : List ℕ :=
  [   187, 189, 190, 215, 219, 221, 191, 309, 231, 235,
   223, 238, 311, 241, 242, 239, 248, 347, 243, 245,
   246, 250, 252, 351, 247, 251, 253, 254, 367, 376,
   414, 255, 373, 374, 378, 380, 455, 375, 379, 381,
   382, 465, 435, 437, 383, 442, 444, 469, 439, 443,
   445, 446, 471, 475, 477, 447]

theorem M1_ok : ∀ i ∈ Finset.range 56,
    maskSum lsU (lgetD M1 i) = i + 89 := by decide

theorem tab : ∀ n, 25 ≤ n → n ≤ 144 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  by_cases h0 : n ≤ 88
  · refine ⟨lgetD M0 (n - 25), ?_⟩
    have h := M0_ok (n - 25) (Finset.mem_range.mpr (by omega))
    omega
  · refine ⟨lgetD M1 (n - 89), ?_⟩
    have h := M1_ok (n - 89) (Finset.mem_range.mpr (by omega))
    omega

theorem coverU : ∀ n, 25 ≤ n → n + 25 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 25 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 25 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (25 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

/-- A concrete instance: `D = {3, 4, 5, 6, 7, 21}`. -/
def D₁ : Finset ℕ := {3, 4, 5, 6, 7, 21}

theorem sigma_D₁ : ∑ d ∈ D₁, (d - 1 : ℚ)⁻¹ = 3 / 2 := by
  unfold D₁; norm_num

theorem B_D₁ : ∑ d ∈ D₁, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 15 / 2 := by
  unfold D₁; norm_num

theorem erdos124_D₁ : ∀ᶠ n in atTop, n ∈ ∑ d ∈ D₁, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_contains (D := D₁) (by decide) (by decide) ?_ ?_
  · rw [sigma_D₁]; norm_num
  · rw [B_D₁, sigma_D₁]; norm_num

end Erdos124.Paper.Base456721
