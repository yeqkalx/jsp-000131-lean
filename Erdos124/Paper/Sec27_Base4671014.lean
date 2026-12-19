import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 6, 7, 10, 14}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 6, 7, 10, 14}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `109` entries for the `9` smallest labels of the row; the remaining
`32` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·49 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4671014

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 6, 7, 10, 14}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 49

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (7, 1), (10, 1), (14, 1),
   (4, 2), (6, 2), (7, 2), (4, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (7, 1), (10, 1), (14, 1),
   (4, 2), (6, 2), (7, 2), (4, 3), (10, 2),
   (14, 2), (6, 3), (4, 4), (7, 3), (10, 3),
   (4, 5), (6, 4), (7, 4), (14, 3), (4, 6),
   (6, 5), (10, 4), (4, 7), (7, 5), (14, 4),
   (6, 6), (4, 8), (10, 5), (7, 6), (4, 9),
   (6, 7), (14, 5), (7, 7), (10, 6), (4, 10),
   (6, 8), (4, 11), (7, 8), (14, 6), (10, 7),
   (6, 9)]

theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide

theorem D₀_nonempty : D₀.Nonempty := by decide

theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ 12 := by decide

theorem bound_Y : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < Y → p.2 < 12 := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ 12 ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)
  have := pow_ge p.1 h1
  unfold labelWeight at h3
  omega

theorem labelsBelow_Y : labelsBelow D₀ 1 Y =
    (D₀ ×ˢ Finset.range 12).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < Y) :=
  labelsBelow_eq_of_range bound_Y (by decide)

theorem labelsBelow_eq : labelsBelow D₀ 1 Y = lsAll.toFinset := by
  rw [labelsBelow_Y]; decide

theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ 1 Y := by
  rw [labelsBelow_eq]; decide

theorem lsU_nodup : lsU.Nodup := by decide

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 157 + 49 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     70, 59, 61, 74, 62, 81, 130, 75, 63, 98, 78, 83,
     85, 99, 79, 89, 102, 90, 87, 106, 103, 91, 93, 107,
     94, 149, 110, 115, 95, 166, 111, 121, 170, 122, 119, 157,
     171, 123, 125, 174, 126, 159, 194, 175, 127, 282, 186, 183,
     295, 198, 187, 189, 202, 190, 209, 307, 203, 191, 226, 206,
     211, 213, 227, 207]
  , [     217, 230, 218, 215, 234, 231, 219, 221, 235, 222, 334, 238,
     243, 223, 335, 239, 249, 346, 250, 247, 359, 347, 251, 253,
     350, 254, 366, 371, 351, 255, 367, 377, 426, 378, 375, 413,
     427, 379, 381, 430, 382, 415, 450, 431, 383]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 109,
    maskSum lsU (getMask i) = i + 49 := by decide

theorem M_ok : ∀ i ∈ Finset.range 109,
    maskSum lsU (getMask i) = i + 49 := by
  intro i hi
  have hi' : i < 109 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 49 ≤ n → n ≤ 157 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 49), ?_⟩
  have h := M_ok (n - 49) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 49 ≤ n → n + 49 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 49 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 49 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (49 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4671014
