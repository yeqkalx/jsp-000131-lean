import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 6, 9, 13, 14}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 6, 9, 13, 14}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `297` entries for the `10` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·58 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4691314

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 6, 9, 13, 14}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 58

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (9, 1), (13, 1), (14, 1),
   (4, 2), (6, 2), (4, 3), (9, 2), (13, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (9, 1), (13, 1), (14, 1),
   (4, 2), (6, 2), (4, 3), (9, 2), (13, 2),
   (14, 2), (6, 3), (4, 4), (9, 3), (4, 5),
   (6, 4), (13, 3), (14, 3), (4, 6), (9, 4),
   (6, 5), (4, 7), (13, 4), (14, 4), (6, 6),
   (9, 5), (4, 8), (4, 9), (6, 7), (13, 5),
   (9, 6), (14, 5), (4, 10), (6, 8), (4, 11),
   (9, 7), (13, 6), (14, 6), (6, 9)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 354 + 58 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     62, 75, 83, 100, 63, 85, 78, 86, 112, 89, 79, 87,
     113, 103, 92, 91, 108, 107, 93, 133, 94, 117, 110, 118,
     95, 121, 111, 119, 140, 139, 124, 123, 141, 149, 125, 150,
     126, 153, 143, 151, 127, 167, 156, 155, 172, 171, 157, 275,
     158, 181, 174, 182, 159, 185, 175, 183, 208, 198, 188, 187,
     209, 199, 189, 285]
  , [     190, 203, 211, 228, 191, 213, 206, 214, 240, 217, 207, 215,
     241, 231, 220, 219, 236, 235, 221, 339, 222, 245, 238, 246,
     223, 249, 239, 247, 343, 369, 252, 251, 347, 364, 253, 349,
     254, 350, 373, 366, 255, 351, 377, 367, 375, 396, 395, 380,
     379, 397, 405, 381, 406, 382, 409, 399, 407, 383, 423, 412,
     411, 428, 427, 413]
  , [     521, 414, 437, 430, 438, 415, 441, 431, 439, 464, 454, 444,
     443, 465, 455, 445, 535, 446, 459, 467, 484, 447, 469, 462,
     470, 496, 473, 463, 471, 497, 487, 476, 475, 492, 491, 477,
     571, 478, 501, 494, 502, 479, 505, 495, 503, 575, 597, 508,
     507, 624, 601, 509, 599, 510, 615, 604, 603, 511, 619, 605,
     645, 606, 629, 622]
  , [     630, 607, 633, 623, 631, 652, 651, 636, 635, 653, 661, 637,
     662, 638, 665, 655, 663, 639, 679, 668, 667, 684, 683, 669,
     787, 670, 693, 686, 694, 671, 697, 687, 695, 720, 710, 700,
     699, 721, 711, 701, 797, 702, 715, 723, 740, 703, 725, 718,
     726, 752, 729, 719, 727, 753, 743, 732, 731, 748, 747, 733,
     851, 734, 757, 750]
  , [     758, 735, 761, 751, 759, 855, 881, 764, 763, 859, 876, 765,
     861, 766, 862, 885, 878, 767, 863, 889, 879, 887, 908, 907,
     892, 891, 909, 917, 893, 918, 894, 921, 911, 919, 895, 935,
     924, 923, 940, 939, 925]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 297,
    maskSum lsU (getMask i) = i + 58 := by decide

theorem M_ok : ∀ i ∈ Finset.range 297,
    maskSum lsU (getMask i) = i + 58 := by
  intro i hi
  have hi' : i < 297 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 58 ≤ n → n ≤ 354 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 58), ?_⟩
  have h := M_ok (n - 58) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 58 ≤ n → n + 58 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 58 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 58 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (58 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4691314
