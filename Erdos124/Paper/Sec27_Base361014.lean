import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 10, 14}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 10, 14}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `333` entries for the `10` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·75 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base361014

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 10, 14}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 75

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (10, 1), (14, 1),
   (3, 3), (6, 2), (3, 4), (10, 2), (14, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (10, 1), (14, 1),
   (3, 3), (6, 2), (3, 4), (10, 2), (14, 2),
   (6, 3), (3, 5), (3, 6), (10, 3), (6, 4),
   (3, 7), (14, 3), (3, 8), (6, 5), (10, 4),
   (3, 9), (14, 4), (6, 6), (3, 10), (10, 5),
   (3, 11), (6, 7), (3, 12), (14, 5), (10, 6),
   (3, 13), (6, 8), (3, 14), (14, 6), (10, 7),
   (6, 9), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 407 + 75 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     94, 105, 112, 95, 106, 113, 103, 107, 114, 129, 109, 115,
     120, 110, 117, 121, 111, 118, 122, 137, 119, 123, 138, 145,
     125, 139, 146, 126, 141, 147, 127, 142, 149, 153, 143, 150,
     154, 261, 151, 155, 262, 266, 157, 168, 267, 158, 169, 176,
     159, 170, 177, 167, 171, 178, 197, 173, 179, 184, 174, 181,
     185, 175, 182, 186]
  , [     205, 183, 187, 206, 213, 189, 207, 214, 190, 325, 215, 191,
     312, 302, 221, 232, 303, 222, 233, 240, 223, 234, 241, 231,
     235, 242, 342, 237, 243, 248, 238, 245, 249, 239, 246, 250,
     350, 247, 251, 351, 362, 253, 359, 363, 254, 385, 365, 255,
     376, 366, 373, 377, 367, 374, 378, 393, 375, 379, 394, 401,
     381, 395, 402, 382]
  , [     397, 403, 383, 398, 405, 409, 399, 406, 410, 522, 407, 411,
     523, 530, 413, 424, 531, 414, 425, 432, 415, 426, 433, 423,
     427, 434, 453, 429, 435, 440, 430, 437, 441, 431, 438, 442,
     461, 439, 443, 462, 469, 445, 463, 470, 446, 558, 471, 447,
     559, 566, 477, 488, 567, 478, 489, 496, 479, 490, 497, 487,
     491, 498, 575, 493]
  , [     499, 504, 494, 501, 505, 495, 502, 506, 618, 503, 507, 619,
     626, 509, 621, 627, 510, 622, 629, 511, 623, 630, 634, 649,
     631, 635, 650, 657, 637, 651, 658, 638, 653, 659, 639, 654,
     661, 665, 655, 662, 666, 773, 663, 667, 774, 778, 669, 680,
     779, 670, 681, 688, 671, 682, 689, 679, 683, 690, 709, 685,
     691, 696, 686, 693]
  , [     697, 687, 694, 698, 717, 695, 699, 718, 725, 701, 719, 726,
     702, 837, 727, 703, 824, 814, 733, 744, 815, 734, 745, 752,
     735, 746, 753, 743, 747, 754, 854, 749, 755, 760, 750, 757,
     761, 751, 758, 762, 862, 759, 763, 863, 874, 765, 871, 875,
     766, 897, 877, 767, 888, 878, 885, 889, 879, 886, 890, 905,
     887, 891, 906, 913]
  , [     893, 907, 914, 894, 909, 915, 895, 910, 917, 921, 911, 918,
     922]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 333,
    maskSum lsU (getMask i) = i + 75 := by decide

theorem M_ok : ∀ i ∈ Finset.range 333,
    maskSum lsU (getMask i) = i + 75 := by
  intro i hi
  have hi' : i < 333 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 75 ≤ n → n ≤ 407 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 75), ?_⟩
  have h := M_ok (n - 75) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 75 ≤ n → n + 75 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 75 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 75 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (75 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base361014
