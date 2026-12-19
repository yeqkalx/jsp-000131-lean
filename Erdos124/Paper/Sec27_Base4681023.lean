import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 6, 8, 10, 23}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 6, 8, 10, 23}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `180` entries for the `9` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·26 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4681023

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 6, 8, 10, 23}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 26

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (8, 1), (10, 1), (4, 2),
   (23, 1), (6, 2), (4, 3), (8, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (8, 1), (10, 1), (4, 2),
   (23, 1), (6, 2), (4, 3), (8, 2), (10, 2),
   (6, 3), (4, 4), (8, 3), (23, 2), (10, 3),
   (4, 5), (6, 4), (4, 6), (8, 4), (6, 5),
   (10, 4), (23, 3), (4, 7), (8, 5), (6, 6),
   (4, 8), (10, 5), (4, 9), (8, 6), (23, 4),
   (6, 7), (10, 6), (4, 10), (6, 8), (8, 7),
   (4, 11), (23, 5), (10, 7), (6, 9)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 205 + 26 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     19, 33, 15, 34, 22, 36, 26, 35, 23, 37, 27, 38,
     29, 42, 30, 39, 66, 43, 31, 45, 67, 46, 69, 51,
     70, 47, 74, 54, 71, 58, 75, 55, 77, 59, 78, 61,
     83, 62, 79, 98, 86, 63, 90, 99, 87, 101, 91, 102,
     93, 106, 94, 103, 134, 107, 95, 109, 135, 110, 139, 115,
     141, 111, 142, 118]
  , [     147, 122, 143, 119, 150, 123, 154, 125, 151, 126, 155, 166,
     157, 127, 158, 167, 194, 171, 159, 173, 195, 174, 197, 179,
     198, 175, 202, 182, 199, 186, 203, 183, 205, 187, 206, 189,
     211, 190, 207, 226, 214, 191, 218, 227, 215, 229, 219, 230,
     221, 234, 222, 231, 390, 235, 223, 237, 391, 238, 395, 243,
     397, 239, 398, 246]
  , [     403, 250, 399, 247, 406, 251, 410, 253, 407, 254, 411, 422,
     413, 255, 414, 423, 450, 427, 415, 429, 451, 430, 453, 435,
     454, 431, 458, 438, 455, 442, 459, 439, 461, 443, 462, 445,
     467, 446, 463, 482, 470, 447, 474, 483, 471, 485, 475, 486,
     477, 490, 478, 487]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 180,
    maskSum lsU (getMask i) = i + 26 := by decide

theorem M_ok : ∀ i ∈ Finset.range 180,
    maskSum lsU (getMask i) = i + 26 := by
  intro i hi
  have hi' : i < 180 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 26 ≤ n → n ≤ 205 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 26), ?_⟩
  have h := M_ok (n - 26) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 26 ≤ n → n + 26 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 26 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 26 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (26 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4681023
