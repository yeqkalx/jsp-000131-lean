import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 8, 9, 24}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 8, 9, 24}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `179` entries for the `10` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·61 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base458924

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 8, 9, 24}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 61

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (9, 1), (4, 2),
   (24, 1), (5, 2), (4, 3), (8, 2), (9, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (9, 1), (4, 2),
   (24, 1), (5, 2), (4, 3), (8, 2), (9, 2),
   (5, 3), (4, 4), (8, 3), (24, 2), (5, 4),
   (9, 3), (4, 5), (5, 5), (4, 6), (8, 4),
   (9, 4), (24, 3), (5, 6), (4, 7), (8, 5),
   (9, 5), (4, 8), (5, 7), (4, 9), (8, 6),
   (24, 4), (5, 8), (9, 6), (4, 10), (5, 9),
   (8, 7), (4, 11), (9, 7), (24, 5), (5, 10)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 239 + 61 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     61, 62, 94, 128, 112, 63, 95, 129, 113, 109, 110, 132,
     116, 115, 111, 133, 117, 118, 122, 144, 135, 119, 123, 145,
     141, 125, 126, 148, 147, 143, 127, 149, 150, 154, 522, 164,
     151, 155, 523, 165, 157, 158, 202, 176, 167, 159, 203, 177,
     173, 174, 206, 180, 179, 175, 207, 181, 182, 186, 218, 586,
     183, 187, 219, 587]
  , [     189, 190, 222, 384, 240, 191, 223, 385, 241, 237, 238, 388,
     244, 243, 239, 389, 245, 246, 250, 400, 391, 247, 251, 401,
     397, 253, 254, 404, 403, 399, 255, 405, 406, 410, 630, 420,
     407, 411, 631, 421, 413, 414, 458, 432, 423, 415, 459, 433,
     429, 430, 462, 436, 435, 431, 463, 437, 438, 442, 474, 714,
     439, 443, 475, 715]
  , [     445, 446, 478, 718, 496, 447, 479, 719, 497, 493, 494, 730,
     500, 499, 495, 731, 501, 502, 506, 734, 896, 503, 507, 735,
     897, 509, 510, 750, 900, 756, 511, 751, 901, 757, 758, 762,
     912, 903, 759, 763, 913, 909, 765, 766, 916, 915, 911, 767,
     917, 918, 922]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 179,
    maskSum lsU (getMask i) = i + 61 := by decide

theorem M_ok : ∀ i ∈ Finset.range 179,
    maskSum lsU (getMask i) = i + 61 := by
  intro i hi
  have hi' : i < 179 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 61 ≤ n → n ≤ 239 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 61), ?_⟩
  have h := M_ok (n - 61) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 61 ≤ n → n + 61 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 61 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 61 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (61 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base458924
