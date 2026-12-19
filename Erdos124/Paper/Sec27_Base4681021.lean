import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 6, 8, 10, 21}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 6, 8, 10, 21}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `182` entries for the `9` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·24 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4681021

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 6, 8, 10, 21}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 24

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (8, 1), (10, 1), (4, 2),
   (21, 1), (6, 2), (4, 3), (8, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (8, 1), (10, 1), (4, 2),
   (21, 1), (6, 2), (4, 3), (8, 2), (10, 2),
   (6, 3), (4, 4), (21, 2), (8, 3), (10, 3),
   (4, 5), (6, 4), (4, 6), (8, 4), (6, 5),
   (21, 3), (10, 4), (4, 7), (8, 5), (6, 6),
   (4, 8), (10, 5), (21, 4), (4, 9), (8, 6),
   (6, 7), (10, 6), (4, 10), (6, 8), (8, 7),
   (21, 5), (4, 11), (10, 7), (6, 9)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 205 + 24 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     14, 33, 19, 34, 15, 36, 22, 35, 26, 37, 23, 38,
     27, 42, 29, 39, 30, 43, 66, 45, 31, 46, 67, 51,
     69, 47, 70, 54, 74, 58, 71, 55, 75, 59, 77, 61,
     78, 62, 83, 98, 79, 63, 86, 99, 90, 101, 87, 102,
     91, 106, 93, 103, 94, 107, 134, 109, 95, 110, 135, 115,
     139, 111, 141, 118]
  , [     142, 122, 147, 119, 143, 123, 150, 125, 154, 126, 151, 166,
     155, 127, 157, 167, 158, 171, 194, 173, 159, 174, 195, 179,
     197, 175, 198, 182, 202, 186, 199, 183, 203, 187, 205, 189,
     206, 190, 211, 226, 207, 191, 214, 227, 218, 229, 215, 230,
     219, 234, 221, 231, 222, 235, 390, 237, 223, 238, 391, 243,
     395, 239, 397, 246]
  , [     398, 250, 403, 247, 399, 251, 406, 253, 410, 254, 407, 422,
     411, 255, 413, 423, 414, 427, 450, 429, 415, 430, 451, 435,
     453, 431, 454, 438, 458, 442, 455, 439, 459, 443, 461, 445,
     462, 446, 467, 482, 463, 447, 470, 483, 474, 485, 471, 486,
     475, 490, 477, 487, 478, 491]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 182,
    maskSum lsU (getMask i) = i + 24 := by decide

theorem M_ok : ∀ i ∈ Finset.range 182,
    maskSum lsU (getMask i) = i + 24 := by
  intro i hi
  have hi' : i < 182 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 24 ≤ n → n ≤ 205 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 24), ?_⟩
  have h := M_ok (n - 24) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 24 ≤ n → n + 24 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 24 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 24 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (24 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4681021
