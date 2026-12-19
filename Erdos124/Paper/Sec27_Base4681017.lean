import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 6, 8, 10, 17}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 6, 8, 10, 17}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `186` entries for the `9` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·20 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4681017

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 6, 8, 10, 17}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 20

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (8, 1), (10, 1), (4, 2),
   (17, 1), (6, 2), (4, 3), (8, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (8, 1), (10, 1), (4, 2),
   (17, 1), (6, 2), (4, 3), (8, 2), (10, 2),
   (6, 3), (4, 4), (17, 2), (8, 3), (10, 3),
   (4, 5), (6, 4), (4, 6), (8, 4), (17, 3),
   (6, 5), (10, 4), (4, 7), (8, 5), (6, 6),
   (4, 8), (17, 4), (10, 5), (4, 9), (8, 6),
   (6, 7), (10, 6), (4, 10), (17, 5), (6, 8),
   (8, 7), (4, 11), (10, 7), (6, 9)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 205 + 20 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     11, 33, 13, 34, 14, 36, 19, 35, 15, 37, 22, 38,
     26, 42, 23, 39, 27, 43, 29, 45, 30, 46, 66, 51,
     31, 47, 67, 54, 69, 58, 70, 55, 74, 59, 71, 61,
     75, 62, 77, 98, 78, 63, 83, 99, 79, 101, 86, 102,
     90, 106, 87, 103, 91, 107, 93, 109, 94, 110, 134, 115,
     95, 111, 135, 118]
  , [     139, 122, 141, 119, 142, 123, 147, 125, 143, 126, 150, 166,
     154, 127, 151, 167, 155, 171, 157, 173, 158, 174, 194, 179,
     159, 175, 195, 182, 197, 186, 198, 183, 202, 187, 199, 189,
     203, 190, 205, 226, 206, 191, 211, 227, 207, 229, 214, 230,
     218, 234, 215, 231, 219, 235, 221, 237, 222, 238, 390, 243,
     223, 239, 391, 246]
  , [     395, 250, 397, 247, 398, 251, 403, 253, 399, 254, 406, 422,
     410, 255, 407, 423, 411, 427, 413, 429, 414, 430, 450, 435,
     415, 431, 451, 438, 453, 442, 454, 439, 458, 443, 455, 445,
     459, 446, 461, 482, 462, 447, 467, 483, 463, 485, 470, 486,
     474, 490, 471, 487, 475, 491, 477, 493, 478, 494]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 186,
    maskSum lsU (getMask i) = i + 20 := by decide

theorem M_ok : ∀ i ∈ Finset.range 186,
    maskSum lsU (getMask i) = i + 20 := by
  intro i hi
  have hi' : i < 186 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 20 ≤ n → n ≤ 205 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 20), ?_⟩
  have h := M_ok (n - 20) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 20 ≤ n → n + 20 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 20 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 20 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (20 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4681017
