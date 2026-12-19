import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 13, 16, 17}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 13, 16, 17}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `328` entries for the `10` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·32 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base37131617

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 13, 16, 17}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 32

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (13, 1), (16, 1),
   (17, 1), (3, 3), (7, 2), (3, 4), (13, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (13, 1), (16, 1),
   (17, 1), (3, 3), (7, 2), (3, 4), (13, 2),
   (3, 5), (16, 2), (17, 2), (7, 3), (3, 6),
   (3, 7), (13, 3), (7, 4), (16, 3), (17, 3),
   (3, 8), (7, 5), (3, 9), (13, 4), (3, 10),
   (16, 4), (17, 4), (7, 6), (3, 11), (13, 5),
   (3, 12), (7, 7), (16, 5), (17, 5), (3, 13),
   (3, 14), (13, 6), (7, 8), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 359 + 32 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     15, 38, 66, 23, 26, 42, 28, 27, 43, 29, 45, 51,
     96, 30, 46, 74, 31, 47, 75, 98, 55, 58, 99, 60,
     59, 104, 61, 79, 102, 133, 62, 90, 106, 63, 91, 107,
     93, 109, 115, 140, 94, 110, 141, 95, 111, 149, 142, 119,
     122, 143, 124, 123, 151, 125, 170, 156, 155, 126, 157, 173,
     127, 224, 158, 174]
  , [     202, 159, 175, 203, 226, 183, 186, 227, 188, 187, 232, 189,
     207, 230, 270, 190, 218, 234, 191, 219, 235, 221, 237, 243,
     283, 222, 238, 301, 223, 239, 286, 302, 247, 250, 303, 252,
     251, 311, 253, 355, 316, 315, 254, 317, 335, 255, 389, 318,
     346, 362, 319, 347, 363, 349, 365, 371, 396, 350, 366, 397,
     351, 367, 405, 398]
  , [     375, 378, 399, 380, 379, 407, 381, 426, 412, 411, 382, 413,
     429, 383, 480, 414, 430, 458, 415, 431, 459, 482, 439, 442,
     483, 444, 443, 488, 445, 463, 486, 524, 446, 474, 490, 447,
     475, 491, 477, 493, 499, 527, 478, 494, 535, 479, 495, 540,
     539, 503, 506, 557, 508, 507, 542, 509, 586, 543, 559, 510,
     610, 567, 511, 611]
  , [     572, 571, 616, 573, 591, 614, 645, 574, 602, 618, 575, 603,
     619, 605, 621, 627, 652, 606, 622, 653, 607, 623, 661, 654,
     631, 634, 655, 636, 635, 663, 637, 682, 668, 667, 638, 669,
     685, 639, 736, 670, 686, 714, 671, 687, 715, 738, 695, 698,
     739, 700, 699, 744, 701, 719, 742, 782, 702, 730, 746, 703,
     731, 747, 733, 749]
  , [     755, 795, 734, 750, 813, 735, 751, 798, 814, 759, 762, 815,
     764, 763, 823, 765, 867, 828, 827, 766, 829, 847, 767, 901,
     830, 858, 874, 831, 859, 875, 861, 877, 883, 908, 862, 878,
     909, 863, 879, 917, 910, 887, 890, 911, 892, 891, 919, 893,
     938, 924, 923, 894, 925, 941, 895, 992, 926, 942, 970, 927,
     943, 971, 994, 951]
  , [     954, 995, 956, 955, 1000, 957, 975, 998]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 328,
    maskSum lsU (getMask i) = i + 32 := by decide

theorem M_ok : ∀ i ∈ Finset.range 328,
    maskSum lsU (getMask i) = i + 32 := by
  intro i hi
  have hi' : i < 328 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 32 ≤ n → n ≤ 359 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 32), ?_⟩
  have h := M_ok (n - 32) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 32 ≤ n → n + 32 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 32 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 32 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (32 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base37131617
