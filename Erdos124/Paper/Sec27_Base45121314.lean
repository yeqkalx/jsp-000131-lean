import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 12, 13, 14}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 12, 13, 14}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `195` entries for the `10` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·114 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base45121314

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 12, 13, 14}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 114

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (12, 1), (13, 1), (14, 1),
   (4, 2), (5, 2), (4, 3), (5, 3), (12, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (12, 1), (13, 1), (14, 1),
   (4, 2), (5, 2), (4, 3), (5, 3), (12, 2),
   (13, 2), (14, 2), (4, 4), (5, 4), (4, 5),
   (12, 3), (13, 3), (14, 3), (5, 5), (4, 6),
   (5, 6), (4, 7), (12, 4), (13, 4), (14, 4),
   (4, 8), (5, 7), (12, 5), (4, 9), (13, 5),
   (5, 8), (14, 5), (4, 10), (5, 9), (12, 6),
   (4, 11), (13, 6), (14, 6), (5, 10)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 308 + 114 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     175, 183, 187, 228, 205, 188, 214, 218, 230, 189, 190, 219,
     231, 235, 191, 257, 236, 244, 221, 222, 237, 238, 246, 223,
     264, 239, 247, 251, 262, 266, 252, 289, 263, 267, 253, 254,
     268, 276, 280, 255, 269, 270, 278, 282, 294, 271, 279, 283,
     295, 299, 284, 519, 300, 308, 285, 286, 301, 302, 310, 287,
     526, 303, 311, 315]
  , [     356, 333, 316, 342, 346, 358, 317, 318, 347, 359, 363, 319,
     558, 364, 372, 349, 350, 365, 366, 374, 351, 572, 367, 375,
     379, 400, 574, 380, 390, 394, 402, 381, 382, 395, 403, 606,
     383, 404, 408, 420, 397, 398, 406, 410, 422, 399, 407, 411,
     423, 427, 412, 638, 428, 436, 413, 414, 429, 430, 438, 415,
     654, 431, 439, 443]
  , [     484, 461, 444, 470, 474, 486, 445, 446, 475, 487, 491, 447,
     686, 492, 500, 477, 478, 493, 494, 502, 479, 700, 495, 503,
     507, 701, 702, 508, 743, 747, 703, 509, 510, 756, 733, 734,
     511, 750, 758, 735, 776, 751, 759, 763, 774, 778, 764, 801,
     775, 779, 765, 766, 780, 788, 792, 767, 781, 782, 790, 794,
     806, 783, 791, 795]
  , [     807, 811, 796]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 195,
    maskSum lsU (getMask i) = i + 114 := by decide

theorem M_ok : ∀ i ∈ Finset.range 195,
    maskSum lsU (getMask i) = i + 114 := by
  intro i hi
  have hi' : i < 195 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 114 ≤ n → n ≤ 308 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 114), ?_⟩
  have h := M_ok (n - 114) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 114 ≤ n → n + 114 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 114 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 114 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (114 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base45121314
