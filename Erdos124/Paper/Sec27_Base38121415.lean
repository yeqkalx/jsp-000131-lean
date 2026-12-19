import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 12, 14, 15}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 12, 14, 15}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `272` entries for the `11` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·151 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38121415

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 12, 14, 15}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 151

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (12, 1), (14, 1),
   (15, 1), (3, 3), (8, 2), (3, 4), (12, 2),
   (14, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (12, 1), (14, 1),
   (15, 1), (3, 3), (8, 2), (3, 4), (12, 2),
   (14, 2), (15, 2), (3, 5), (8, 3), (3, 6),
   (12, 3), (3, 7), (14, 3), (15, 3), (8, 4),
   (3, 8), (3, 9), (12, 4), (8, 5), (14, 4),
   (15, 4), (3, 10), (3, 11), (12, 5), (8, 6),
   (3, 12), (14, 5), (15, 5), (3, 13), (8, 7),
   (12, 6), (3, 14), (14, 6), (15, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 422 + 151 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     350, 255, 386, 351, 367, 387, 375, 380, 400, 379, 381, 390,
     417, 519, 391, 382, 402, 395, 383, 403, 405, 421, 526, 398,
     425, 406, 399, 535, 407, 412, 428, 411, 413, 429, 435, 437,
     457, 414, 430, 481, 415, 431, 460, 439, 444, 461, 443, 445,
     485, 590, 462, 489, 446, 463, 575, 447, 476, 492, 475, 477,
     493, 499, 501, 606]
  , [     478, 494, 607, 479, 495, 631, 503, 508, 635, 507, 509, 673,
     1046, 647, 638, 510, 651, 639, 511, 661, 677, 771, 654, 681,
     662, 655, 1121, 663, 668, 684, 667, 669, 685, 691, 693, 713,
     670, 686, 737, 671, 687, 716, 695, 700, 717, 699, 701, 741,
     797, 718, 745, 702, 719, 798, 703, 732, 748, 731, 733, 749,
     755, 757, 827, 734]
  , [     750, 1159, 735, 751, 830, 759, 764, 831, 763, 765, 859, 861,
     877, 883, 766, 1175, 862, 767, 898, 863, 879, 899, 887, 892,
     912, 891, 893, 902, 929, 1228, 903, 894, 914, 907, 895, 915,
     917, 933, 1257, 910, 937, 918, 911, 1244, 919, 924, 940, 923,
     925, 941, 947, 949, 969, 926, 942, 993, 927, 943, 972, 951,
     956, 973, 955, 957]
  , [     997, 1395, 974, 1001, 958, 975, 1410, 959, 988, 1004, 987, 989,
     1005, 1011, 1013, 1414, 990, 1006, 1415, 991, 1007, 1419, 1015, 1020,
     1429, 1019, 1021, 1422, 1449, 1430, 1423, 1022, 1431, 1436, 1023, 1435,
     1437, 1453, 1459, 1461, 1481, 1438, 1454, 1505, 1439, 1455, 1484, 1463,
     1468, 1485, 1467, 1469, 1509, 1614, 1486, 1513, 1470, 1487, 1599, 1471,
     1500, 1516, 1499, 1501]
  , [     1517, 1523, 1525, 1630, 1502, 1518, 1631, 1503, 1519, 1655, 1527, 1532,
     1659, 1531, 1533, 1697]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 272,
    maskSum lsU (getMask i) = i + 151 := by decide

theorem M_ok : ∀ i ∈ Finset.range 272,
    maskSum lsU (getMask i) = i + 151 := by
  intro i hi
  have hi' : i < 272 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 151 ≤ n → n ≤ 422 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 151), ?_⟩
  have h := M_ok (n - 151) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 151 ≤ n → n + 151 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 151 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 151 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (151 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base38121415
