import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 6, 9}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 6, 9}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `139` entries for the `9` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·54 − 1`; no condition is imposed on the
extra rows of `D`.  The tuple `{3, 4, 5, 6, 9}` is recorded as a concrete instance.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4569

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 6, 9}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 54

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (6, 1), (9, 1), (4, 2),
   (5, 2), (6, 2), (4, 3), (9, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (6, 1), (9, 1), (4, 2),
   (5, 2), (6, 2), (4, 3), (9, 2), (5, 3),
   (6, 3), (4, 4), (5, 4), (9, 3), (4, 5),
   (6, 4), (5, 5), (4, 6), (9, 4), (6, 5),
   (5, 6), (4, 7), (6, 6), (9, 5), (4, 8),
   (5, 7), (4, 9), (6, 7), (5, 8), (9, 6),
   (4, 10), (6, 8), (5, 9), (4, 11), (9, 7),
   (5, 10), (6, 9)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 192 + 54 := by decide

def M0 : List ℕ :=
  [   57, 58, 55, 82, 84, 59, 61, 62, 85, 86,
   128, 63, 90, 87, 129, 130, 91, 93, 94, 131,
   105, 106, 95, 112, 138, 107, 109, 110, 114, 116,
   142, 111, 115, 117, 118, 147, 121, 122, 119, 153,
   154, 123, 125, 126, 155, 157, 158, 127, 169, 170,
   159, 176, 196, 171, 173, 174, 178, 180, 279, 175,
   179, 181, 182, 286]

theorem M0_ok : ∀ i ∈ Finset.range 64,
    maskSum lsU (lgetD M0 i) = i + 54 := by decide

def M1 : List ℕ :=
  [   185, 186, 183, 210, 212, 187, 189, 190, 213, 214,
   308, 191, 218, 215, 309, 310, 219, 221, 222, 311,
   233, 234, 223, 240, 318, 235, 237, 238, 242, 244,
   343, 239, 243, 245, 246, 350, 249, 250, 247, 351,
   368, 251, 253, 254, 366, 370, 372, 255, 367, 371,
   373, 374, 403, 377, 378, 375, 409, 410, 379, 381,
   382, 411, 413, 414]

theorem M1_ok : ∀ i ∈ Finset.range 64,
    maskSum lsU (lgetD M1 i) = i + 118 := by decide

def M2 : List ℕ :=
  [   383, 425, 426, 415, 432, 452, 427, 429, 430, 434,
   436]

theorem M2_ok : ∀ i ∈ Finset.range 11,
    maskSum lsU (lgetD M2 i) = i + 182 := by decide

theorem tab : ∀ n, 54 ≤ n → n ≤ 192 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  by_cases h0 : n ≤ 117
  · refine ⟨lgetD M0 (n - 54), ?_⟩
    have h := M0_ok (n - 54) (Finset.mem_range.mpr (by omega))
    omega
  by_cases h1 : n ≤ 181
  · refine ⟨lgetD M1 (n - 118), ?_⟩
    have h := M1_ok (n - 118) (Finset.mem_range.mpr (by omega))
    omega
  · refine ⟨lgetD M2 (n - 182), ?_⟩
    have h := M2_ok (n - 182) (Finset.mem_range.mpr (by omega))
    omega

theorem coverU : ∀ n, 54 ≤ n → n + 54 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 54 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 54 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (54 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

/-- A concrete instance: `D = {3, 4, 5, 6, 9}`. -/
def D₁ : Finset ℕ := {3, 4, 5, 6, 9}

theorem sigma_D₁ : ∑ d ∈ D₁, (d - 1 : ℚ)⁻¹ = 169 / 120 := by
  unfold D₁; norm_num

theorem B_D₁ : ∑ d ∈ D₁, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 769 / 120 := by
  unfold D₁; norm_num

theorem erdos124_D₁ : ∀ᶠ n in atTop, n ∈ ∑ d ∈ D₁, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_contains (D := D₁) (by decide) (by decide) ?_ ?_
  · rw [sigma_D₁]; norm_num
  · rw [B_D₁, sigma_D₁]; norm_num

end Erdos124.Paper.Base4569
