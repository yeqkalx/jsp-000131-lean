import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 4, 10, 13}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 4, 10, 13}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `104` entries for the `9` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·62 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base341013

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 4, 10, 13}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 62

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (10, 1), (13, 1),
   (4, 2), (3, 3), (4, 3), (3, 4)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (10, 1), (13, 1),
   (4, 2), (3, 3), (4, 3), (3, 4), (10, 2),
   (13, 2), (3, 5), (4, 4), (3, 6), (10, 3),
   (4, 5), (3, 7), (13, 3), (4, 6), (3, 8),
   (10, 4), (4, 7), (3, 9), (13, 4), (3, 10),
   (4, 8), (10, 5), (3, 11), (4, 9), (13, 5),
   (3, 12), (10, 6), (4, 10), (3, 13), (4, 11),
   (3, 14), (13, 6), (10, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 165 + 62 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     93, 94, 128, 109, 95, 129, 117, 111, 122, 131, 119, 123,
     136, 124, 133, 134, 125, 126, 135, 139, 127, 140, 147, 258,
     141, 142, 259, 149, 143, 154, 165, 151, 155, 194, 156, 171,
     195, 157, 158, 200, 173, 159, 198, 181, 175, 186, 203, 183,
     187, 211, 188, 205, 206, 189, 190, 207, 218, 191, 215, 219,
     309, 220, 235, 331]
  , [     221, 222, 339, 237, 223, 334, 245, 239, 250, 346, 247, 251,
     347, 252, 348, 363, 253, 254, 350, 384, 255, 351, 385, 373,
     367, 378, 387, 375, 379, 392, 380, 389, 390, 381, 382, 391,
     395, 383, 396, 403]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 104,
    maskSum lsU (getMask i) = i + 62 := by decide

theorem M_ok : ∀ i ∈ Finset.range 104,
    maskSum lsU (getMask i) = i + 62 := by
  intro i hi
  have hi' : i < 104 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 62 ≤ n → n ≤ 165 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 62), ?_⟩
  have h := M_ok (n - 62) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 62 ≤ n → n + 62 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 62 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 62 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (62 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

/-- A concrete instance: `D = {3, 4, 10, 13}`. -/
def D₁ : Finset ℕ := {3, 4, 10, 13}

theorem sigma_D₁ : ∑ d ∈ D₁, (d - 1 : ℚ)⁻¹ = 37 / 36 := by
  unfold D₁; norm_num

theorem B_D₁ : ∑ d ∈ D₁, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 181 / 36 := by
  unfold D₁; norm_num

theorem erdos124_D₁ : ∀ᶠ n in atTop, n ∈ ∑ d ∈ D₁, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_contains (D := D₁) (by decide) (by decide) ?_ ?_
  · rw [sigma_D₁]; norm_num
  · rw [B_D₁, sigma_D₁]; norm_num

end Erdos124.Paper.Base341013
