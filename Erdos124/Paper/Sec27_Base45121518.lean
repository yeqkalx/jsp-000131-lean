import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 12, 15, 18}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 12, 15, 18}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `350` entries for the `11` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·152 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base45121518

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 12, 15, 18}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 152

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (12, 1), (15, 1), (4, 2),
   (18, 1), (5, 2), (4, 3), (5, 3), (12, 2),
   (15, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (12, 1), (15, 1), (4, 2),
   (18, 1), (5, 2), (4, 3), (5, 3), (12, 2),
   (15, 2), (4, 4), (18, 2), (5, 4), (4, 5),
   (12, 3), (5, 5), (15, 3), (4, 6), (18, 3),
   (5, 6), (4, 7), (12, 4), (15, 4), (4, 8),
   (5, 7), (18, 4), (12, 5), (4, 9), (5, 8),
   (15, 5), (4, 10), (18, 5), (5, 9), (12, 6),
   (4, 11), (5, 10), (15, 6)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 501 + 152 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     268, 276, 253, 254, 269, 270, 278, 255, 281, 271, 279, 298,
     295, 283, 325, 299, 284, 329, 300, 308, 285, 286, 301, 302,
     310, 287, 313, 303, 311, 333, 334, 315, 357, 345, 316, 343,
     362, 359, 317, 318, 363, 348, 386, 319, 372, 349, 350, 365,
     366, 374, 351, 377, 367, 375, 390, 416, 379, 394, 391, 380,
     418, 395, 403, 381]
  , [     382, 404, 449, 420, 383, 398, 406, 421, 409, 399, 407, 426,
     423, 411, 453, 427, 412, 457, 428, 436, 413, 414, 429, 430,
     438, 415, 441, 431, 439, 461, 462, 443, 485, 473, 444, 471,
     490, 487, 445, 446, 491, 476, 686, 447, 500, 477, 478, 493,
     494, 502, 479, 505, 495, 503, 727, 746, 507, 701, 702, 508,
     732, 1055, 703, 509]
  , [     510, 734, 749, 750, 511, 735, 761, 751, 759, 778, 775, 763,
     802, 779, 764, 1087, 780, 788, 765, 766, 781, 782, 790, 767,
     793, 783, 791, 810, 807, 795, 837, 811, 796, 841, 812, 820,
     797, 798, 813, 814, 822, 799, 825, 815, 823, 845, 846, 827,
     869, 857, 828, 855, 874, 871, 829, 830, 875, 860, 898, 831,
     884, 861, 862, 877]
  , [     878, 886, 863, 889, 879, 887, 902, 928, 891, 906, 903, 892,
     930, 907, 915, 893, 894, 916, 961, 932, 895, 910, 918, 933,
     921, 911, 919, 938, 935, 923, 965, 939, 924, 969, 940, 948,
     925, 926, 941, 942, 950, 927, 953, 943, 951, 973, 974, 955,
     997, 985, 956, 983, 1002, 999, 957, 958, 1003, 988, 1311, 959,
     1012, 989, 990, 1005]
  , [     1006, 1014, 991, 1017, 1007, 1015, 1383, 1341, 1019, 1387, 1372, 1020,
     1343, 1396, 1373, 1021, 1022, 1390, 1398, 1375, 1023, 1391, 1399, 1414,
     1440, 1403, 1418, 1415, 1404, 1442, 1419, 1427, 1405, 1406, 1428, 1473,
     1444, 1407, 1422, 1430, 1445, 1433, 1423, 1431, 1450, 1447, 1435, 1477,
     1451, 1436, 1481, 1452, 1460, 1437, 1438, 1453, 1454, 1462, 1439, 1465,
     1455, 1463, 1485, 1486]
  , [     1467, 1509, 1497, 1468, 1495, 1514, 1511, 1469, 1470, 1515, 1500, 1710,
     1471, 1524, 1501, 1502, 1517, 1518, 1526, 1503, 1529, 1519, 1527, 1751,
     1770, 1531, 1725, 1726, 1532, 1756]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 350,
    maskSum lsU (getMask i) = i + 152 := by decide

theorem M_ok : ∀ i ∈ Finset.range 350,
    maskSum lsU (getMask i) = i + 152 := by
  intro i hi
  have hi' : i < 350 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 152 ≤ n → n ≤ 501 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 152), ?_⟩
  have h := M_ok (n - 152) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 152 ≤ n → n + 152 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 152 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 152 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (152 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base45121518
