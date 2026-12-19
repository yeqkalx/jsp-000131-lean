import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 4, 14, 22}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 4, 14, 22}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `387` entries for the `10` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·25 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base341422

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 4, 14, 22}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 25

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (14, 1), (4, 2),
   (22, 1), (3, 3), (4, 3), (3, 4), (14, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (14, 1), (4, 2),
   (22, 1), (3, 3), (4, 3), (3, 4), (14, 2),
   (3, 5), (4, 4), (22, 2), (3, 6), (4, 5),
   (3, 7), (14, 3), (4, 6), (3, 8), (22, 3),
   (4, 7), (3, 9), (14, 4), (3, 10), (4, 8),
   (3, 11), (22, 4), (4, 9), (3, 12), (14, 5),
   (4, 10), (3, 13), (4, 11), (3, 14), (22, 5),
   (14, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 411 + 25 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     20, 13, 14, 21, 22, 15, 36, 23, 25, 26, 38, 40,
     27, 39, 28, 42, 49, 29, 30, 73, 44, 31, 52, 45,
     46, 53, 54, 47, 77, 55, 57, 58, 79, 100, 59, 89,
     60, 102, 104, 61, 62, 92, 106, 63, 93, 94, 131, 108,
     95, 116, 109, 110, 117, 118, 111, 135, 119, 121, 122, 146,
     139, 123, 140, 124]
  , [     148, 141, 125, 126, 150, 143, 127, 151, 153, 154, 166, 168,
     155, 167, 156, 170, 177, 157, 158, 201, 172, 159, 180, 173,
     174, 181, 182, 175, 205, 183, 185, 186, 207, 228, 187, 217,
     188, 230, 232, 189, 190, 220, 234, 191, 221, 222, 311, 236,
     223, 244, 237, 238, 245, 246, 239, 360, 247, 249, 250, 362,
     319, 251, 350, 252]
  , [     364, 351, 253, 254, 366, 373, 255, 367, 391, 375, 377, 378,
     402, 395, 379, 396, 380, 404, 397, 381, 382, 406, 399, 383,
     407, 409, 410, 422, 424, 411, 423, 412, 426, 433, 413, 414,
     457, 428, 415, 436, 429, 430, 437, 438, 431, 461, 439, 441,
     442, 463, 484, 443, 473, 444, 486, 488, 445, 446, 476, 490,
     447, 477, 478, 530]
  , [     492, 479, 500, 493, 494, 501, 502, 495, 534, 503, 505, 506,
     537, 538, 507, 552, 508, 551, 540, 509, 510, 541, 542, 511,
     556, 543, 564, 557, 558, 565, 566, 559, 589, 567, 569, 570,
     591, 612, 571, 601, 572, 614, 616, 573, 574, 604, 618, 575,
     605, 606, 643, 620, 607, 628, 621, 622, 629, 630, 623, 647,
     631, 633, 634, 658]
  , [     651, 635, 652, 636, 660, 653, 637, 638, 662, 655, 639, 663,
     665, 666, 678, 680, 667, 679, 668, 682, 689, 669, 670, 713,
     684, 671, 692, 685, 686, 693, 694, 687, 717, 695, 697, 698,
     719, 740, 699, 729, 700, 742, 744, 701, 702, 732, 746, 703,
     733, 734, 823, 748, 735, 756, 749, 750, 757, 758, 751, 872,
     759, 761, 762, 874]
  , [     831, 763, 862, 764, 876, 863, 765, 766, 878, 885, 767, 879,
     903, 887, 889, 890, 914, 907, 891, 908, 892, 916, 909, 893,
     894, 918, 911, 895, 919, 921, 922, 934, 936, 923, 935, 924,
     938, 945, 925, 926, 969, 940, 927, 948, 941, 942, 949, 950,
     943, 973, 951, 953, 954, 975, 996, 955, 985, 956, 998, 1000,
     957, 958, 988, 1002]
  , [     959, 989, 990]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 387,
    maskSum lsU (getMask i) = i + 25 := by decide

theorem M_ok : ∀ i ∈ Finset.range 387,
    maskSum lsU (getMask i) = i + 25 := by
  intro i hi
  have hi' : i < 387 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 25 ≤ n → n ≤ 411 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 25), ?_⟩
  have h := M_ok (n - 25) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 25 ≤ n → n + 25 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 25 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 25 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (25 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base341422
