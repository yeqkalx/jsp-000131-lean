import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 11, 12, 17}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 11, 12, 17}` and the cutoff `k = 1` at the cap `Y = 67108864`.  The seed certificate is a
mask table with `273` entries for the `11` smallest labels of the row; the remaining
`32` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·136 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base45111217

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 11, 12, 17}

/-- The cap. -/
def Y : ℕ := 67108864

/-- The edge of the seed interval. -/
def E : ℕ := 136

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (11, 1), (12, 1), (4, 2),
   (17, 1), (5, 2), (4, 3), (11, 2), (5, 3),
   (12, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (11, 1), (12, 1), (4, 2),
   (17, 1), (5, 2), (4, 3), (11, 2), (5, 3),
   (12, 2), (4, 4), (17, 2), (5, 4), (4, 5),
   (11, 3), (12, 3), (5, 5), (4, 6), (17, 3),
   (11, 4), (5, 6), (4, 7), (12, 4), (4, 8),
   (5, 7), (17, 4), (11, 5), (12, 5), (4, 9),
   (5, 8), (4, 10), (17, 5), (11, 6), (5, 9),
   (12, 6), (4, 11), (5, 10), (4, 12), (11, 7),
   (17, 6), (12, 7), (5, 11)]

theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide

theorem D₀_nonempty : D₀.Nonempty := by decide

theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ 13 := by decide

theorem bound_Y : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < Y → p.2 < 13 := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ 13 ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)
  have := pow_ge p.1 h1
  unfold labelWeight at h3
  omega

theorem labelsBelow_Y : labelsBelow D₀ 1 Y =
    (D₀ ×ˢ Finset.range 13).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < Y) :=
  labelsBelow_eq_of_range bound_Y (by decide)

theorem labelsBelow_eq : labelsBelow D₀ 1 Y = lsAll.toFinset := by
  rw [labelsBelow_Y]; decide

theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ 1 Y := by
  rw [labelsBelow_eq]; decide

theorem lsU_nodup : lsU.Nodup := by decide

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 408 + 136 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     261, 223, 239, 250, 517, 263, 247, 251, 268, 252, 275, 291,
     269, 253, 254, 322, 277, 271, 255, 298, 533, 279, 283, 299,
     284, 300, 326, 307, 285, 286, 302, 331, 354, 287, 303, 314,
     355, 333, 311, 315, 611, 316, 335, 346, 362, 317, 318, 347,
     363, 348, 319, 603, 371, 349, 350, 366, 627, 605, 351, 367,
     378, 392, 607, 375]
  , [     379, 390, 380, 631, 635, 391, 381, 382, 396, 647, 403, 383,
     397, 398, 424, 450, 405, 399, 410, 426, 661, 407, 411, 427,
     412, 428, 454, 435, 413, 414, 430, 459, 482, 415, 431, 442,
     483, 461, 439, 443, 739, 444, 463, 474, 490, 445, 446, 475,
     491, 476, 447, 731, 499, 477, 478, 494, 755, 733, 479, 495,
     506, 773, 735, 503]
  , [     507, 1231, 508, 759, 763, 780, 509, 510, 803, 781, 765, 511,
     834, 789, 783, 767, 810, 1247, 791, 795, 811, 796, 812, 838,
     819, 797, 798, 814, 843, 866, 799, 815, 826, 867, 845, 823,
     827, 1303, 828, 847, 858, 874, 829, 830, 859, 875, 860, 831,
     1378, 883, 861, 862, 878, 1357, 1335, 863, 879, 890, 904, 1370,
     887, 891, 902, 892]
  , [     1387, 1372, 903, 893, 894, 908, 1374, 915, 895, 909, 910, 936,
     962, 917, 911, 922, 938, 1414, 919, 923, 939, 924, 940, 966,
     947, 925, 926, 942, 971, 994, 927, 943, 954, 995, 973, 951,
     955, 1431, 956, 975, 986, 1002, 957, 958, 987, 1003, 988, 959,
     1506, 1011, 989, 990, 1006, 1485, 1463, 991, 1007, 1018, 1487, 1498,
     1015, 1019, 1470, 1020]
  , [     1515, 1500, 1471, 1021, 1022, 1501, 1502, 1518, 1023, 1757, 1503, 1519,
     1530, 1797, 1759, 1527, 1531]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 273,
    maskSum lsU (getMask i) = i + 136 := by decide

theorem M_ok : ∀ i ∈ Finset.range 273,
    maskSum lsU (getMask i) = i + 136 := by
  intro i hi
  have hi' : i < 273 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 136 ≤ n → n ≤ 408 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 136), ?_⟩
  have h := M_ok (n - 136) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 136 ≤ n → n + 136 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 136 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 136 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (136 : ℚ) - 1 ≤
      (67108864 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base45111217
