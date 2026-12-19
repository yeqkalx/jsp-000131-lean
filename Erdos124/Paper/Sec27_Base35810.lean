import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 8, 10}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 8, 10}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `115` entries for the `9` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·59 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base35810

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 8, 10}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 59

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (8, 1), (3, 2), (10, 1),
   (5, 2), (3, 3), (8, 2), (3, 4)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (8, 1), (3, 2), (10, 1),
   (5, 2), (3, 3), (8, 2), (3, 4), (10, 2),
   (5, 3), (3, 5), (8, 3), (5, 4), (3, 6),
   (10, 3), (3, 7), (5, 5), (8, 4), (3, 8),
   (10, 4), (5, 6), (3, 9), (8, 5), (3, 10),
   (5, 7), (10, 5), (3, 11), (8, 6), (5, 8),
   (3, 12), (10, 6), (3, 13), (5, 9), (8, 7),
   (3, 14), (5, 10), (10, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 173 + 59 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     94, 63, 104, 95, 101, 105, 102, 106, 114, 103, 107, 115,
     120, 109, 117, 110, 118, 122, 111, 119, 123, 135, 139, 125,
     152, 126, 149, 142, 127, 154, 143, 151, 155, 161, 265, 157,
     266, 158, 163, 168, 159, 165, 169, 166, 170, 178, 167, 171,
     179, 184, 173, 181, 174, 182, 186, 175, 183, 187, 215, 219,
     189, 298, 190, 295]
  , [     222, 191, 232, 223, 229, 233, 230, 234, 242, 231, 235, 243,
     248, 237, 245, 238, 246, 250, 239, 247, 251, 357, 361, 253,
     362, 254, 359, 363, 255, 376, 365, 373, 366, 374, 378, 367,
     375, 379, 391, 395, 381, 408, 382, 405, 398, 383, 410, 399,
     407, 411, 417]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 115,
    maskSum lsU (getMask i) = i + 59 := by decide

theorem M_ok : ∀ i ∈ Finset.range 115,
    maskSum lsU (getMask i) = i + 59 := by
  intro i hi
  have hi' : i < 115 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 59 ≤ n → n ≤ 173 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 59), ?_⟩
  have h := M_ok (n - 59) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 59 ≤ n → n + 59 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 59 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 59 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (59 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

/-- A concrete instance: `D = {3, 5, 8, 10}`. -/
def D₁ : Finset ℕ := {3, 5, 8, 10}

theorem sigma_D₁ : ∑ d ∈ D₁, (d - 1 : ℚ)⁻¹ = 253 / 252 := by
  unfold D₁; norm_num

theorem B_D₁ : ∑ d ∈ D₁, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 1261 / 252 := by
  unfold D₁; norm_num

theorem erdos124_D₁ : ∀ᶠ n in atTop, n ∈ ∑ d ∈ D₁, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_contains (D := D₁) (by decide) (by decide) ?_ ?_
  · rw [sigma_D₁]; norm_num
  · rw [B_D₁, sigma_D₁]; norm_num

end Erdos124.Paper.Base35810
