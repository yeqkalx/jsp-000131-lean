import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 11, 12, 26}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 11, 12, 26}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `142` entries for the `9` smallest labels of the row; the remaining
`32` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·35 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base36111226

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 11, 12, 26}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 35

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (11, 1), (12, 1),
   (26, 1), (3, 3), (6, 2), (3, 4)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (11, 1), (12, 1),
   (26, 1), (3, 3), (6, 2), (3, 4), (11, 2),
   (12, 2), (6, 3), (3, 5), (26, 2), (3, 6),
   (6, 4), (11, 3), (12, 3), (3, 7), (3, 8),
   (6, 5), (11, 4), (26, 3), (3, 9), (12, 4),
   (6, 6), (3, 10), (11, 5), (3, 11), (12, 5),
   (6, 7), (26, 4), (3, 12), (3, 13), (6, 8),
   (11, 6), (12, 6), (3, 14), (6, 9), (26, 5),
   (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 176 + 35 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     29, 67, 40, 30, 69, 41, 31, 70, 42, 39, 71, 43,
     51, 83, 45, 53, 85, 46, 54, 86, 47, 55, 87, 59,
     91, 149, 61, 93, 150, 62, 94, 151, 63, 95, 194, 106,
     103, 195, 107, 115, 197, 109, 117, 198, 110, 118, 199, 111,
     119, 211, 123, 181, 213, 125, 182, 214, 126, 183, 215, 127,
     219, 262, 189, 221]
  , [     263, 190, 222, 275, 191, 223, 277, 234, 231, 278, 235, 243,
     279, 237, 245, 322, 238, 246, 323, 239, 247, 325, 251, 287,
     326, 253, 295, 327, 254, 307, 339, 255, 309, 341, 302, 310,
     342, 303, 311, 343, 315, 347, 405, 317, 349, 406, 318, 350,
     407, 319, 351, 450, 362, 359, 451, 363, 371, 453, 365, 373,
     454, 366, 374, 455]
  , [     367, 375, 467, 379, 437, 469, 381, 438, 470, 382, 439, 471,
     383, 475]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 142,
    maskSum lsU (getMask i) = i + 35 := by decide

theorem M_ok : ∀ i ∈ Finset.range 142,
    maskSum lsU (getMask i) = i + 35 := by
  intro i hi
  have hi' : i < 142 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 35 ≤ n → n ≤ 176 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 35), ?_⟩
  have h := M_ok (n - 35) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 35 ≤ n → n + 35 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 35 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 35 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (35 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base36111226
