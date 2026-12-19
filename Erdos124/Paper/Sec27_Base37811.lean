import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 8, 11}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 8, 11}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `178` entries for the `9` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·41 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base37811

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 8, 11}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 41

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (8, 1), (3, 2), (11, 1),
   (3, 3), (7, 2), (8, 2), (3, 4)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (8, 1), (3, 2), (11, 1),
   (3, 3), (7, 2), (8, 2), (3, 4), (11, 2),
   (3, 5), (7, 3), (8, 3), (3, 6), (11, 3),
   (3, 7), (7, 4), (8, 4), (3, 8), (11, 4),
   (7, 5), (3, 9), (8, 5), (3, 10), (7, 6),
   (11, 5), (3, 11), (8, 6), (3, 12), (7, 7),
   (3, 13), (11, 6), (8, 7), (3, 14), (7, 8),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 218 + 41 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     49, 38, 42, 44, 39, 43, 45, 51, 53, 57, 46, 65,
     54, 47, 60, 55, 59, 61, 67, 69, 73, 62, 81, 70,
     63, 76, 71, 75, 77, 83, 85, 89, 78, 131, 86, 79,
     92, 87, 91, 93, 140, 135, 98, 94, 104, 99, 95, 105,
     260, 113, 102, 106, 108, 103, 107, 109, 115, 117, 121, 110,
     163, 118, 111, 124]
  , [     119, 123, 125, 172, 167, 171, 126, 179, 181, 127, 174, 193,
     182, 175, 188, 183, 187, 189, 195, 197, 201, 190, 209, 198,
     191, 204, 199, 203, 205, 211, 213, 217, 206, 315, 214, 207,
     220, 215, 219, 221, 326, 319, 226, 222, 232, 227, 223, 233,
     345, 241, 230, 234, 236, 231, 235, 237, 243, 245, 249, 238,
     350, 246, 239, 252]
  , [     247, 251, 253, 358, 362, 364, 254, 363, 365, 255, 373, 377,
     366, 419, 374, 367, 380, 375, 379, 381, 428, 423, 427, 382,
     435, 437, 383, 430, 449, 438, 431, 444, 439, 443, 445, 451,
     453, 457, 446, 465, 454, 447, 460, 455, 459, 461, 467, 469,
     473, 462]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 178,
    maskSum lsU (getMask i) = i + 41 := by decide

theorem M_ok : ∀ i ∈ Finset.range 178,
    maskSum lsU (getMask i) = i + 41 := by
  intro i hi
  have hi' : i < 178 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 41 ≤ n → n ≤ 218 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 41), ?_⟩
  have h := M_ok (n - 41) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 41 ≤ n → n + 41 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 41 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 41 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (41 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base37811
