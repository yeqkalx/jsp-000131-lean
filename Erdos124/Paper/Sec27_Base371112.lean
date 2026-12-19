import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 11, 12}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 11, 12}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `456` entries for the `11` smallest labels of the row; the remaining
`24` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·126 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base371112

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 11, 12}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 126

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (11, 1), (12, 1),
   (3, 3), (7, 2), (3, 4), (11, 2), (12, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (11, 1), (12, 1),
   (3, 3), (7, 2), (3, 4), (11, 2), (12, 2),
   (3, 5), (7, 3), (3, 6), (11, 3), (12, 3),
   (3, 7), (7, 4), (3, 8), (11, 4), (7, 5),
   (3, 9), (12, 4), (3, 10), (7, 6), (11, 5),
   (3, 11), (12, 5), (3, 12), (7, 7), (3, 13),
   (11, 6), (12, 6), (3, 14), (7, 8), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 581 + 126 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     170, 167, 172, 171, 179, 173, 181, 193, 185, 174, 182, 194,
     175, 183, 188, 187, 197, 189, 201, 209, 198, 190, 202, 199,
     191, 203, 211, 205, 213, 290, 217, 206, 214, 296, 207, 215,
     220, 219, 226, 221, 228, 227, 232, 222, 307, 233, 223, 230,
     313, 234, 231, 236, 235, 243, 237, 245, 325, 249, 238, 246,
     326, 239, 247, 252]
  , [     251, 331, 253, 333, 341, 565, 254, 334, 342, 255, 335, 343,
     348, 347, 354, 349, 356, 355, 360, 350, 574, 361, 351, 358,
     389, 362, 359, 364, 363, 371, 365, 373, 396, 377, 366, 374,
     405, 367, 375, 380, 379, 616, 381, 407, 412, 411, 382, 413,
     420, 383, 424, 414, 627, 425, 415, 422, 633, 426, 423, 428,
     427, 435, 429, 437]
  , [     449, 441, 430, 438, 450, 431, 439, 444, 443, 453, 445, 457,
     465, 454, 446, 458, 455, 447, 459, 467, 461, 469, 693, 473,
     462, 470, 694, 463, 471, 476, 475, 482, 477, 484, 483, 488,
     478, 702, 489, 479, 486, 715, 490, 487, 492, 491, 499, 493,
     501, 808, 505, 494, 502, 731, 495, 503, 508, 507, 744, 509,
     819, 745, 735, 510]
  , [     825, 746, 511, 748, 747, 755, 749, 757, 837, 761, 750, 758,
     838, 751, 759, 764, 763, 843, 765, 845, 853, 1132, 766, 846,
     854, 767, 847, 855, 860, 859, 866, 861, 868, 867, 872, 862,
     1149, 873, 863, 870, 901, 874, 871, 876, 875, 883, 877, 885,
     908, 889, 878, 886, 917, 879, 887, 892, 891, 1205, 893, 919,
     924, 923, 894, 925]
  , [     932, 895, 936, 926, 1213, 937, 927, 934, 1214, 938, 935, 940,
     939, 947, 941, 949, 961, 953, 942, 950, 962, 943, 951, 956,
     955, 965, 957, 969, 977, 966, 958, 970, 967, 959, 971, 979,
     973, 981, 1260, 985, 974, 982, 1269, 975, 983, 988, 987, 994,
     989, 996, 995, 1000, 990, 1277, 1001, 991, 998, 1278, 1002, 999,
     1004, 1003, 1011, 1005]
  , [     1013, 1378, 1017, 1006, 1014, 1384, 1007, 1015, 1020, 1019, 1382, 1021,
     1386, 1383, 1388, 1022, 1395, 1389, 1023, 1420, 1401, 1390, 1398, 1429,
     1391, 1399, 1404, 1403, 1640, 1405, 1431, 1436, 1435, 1406, 1437, 1444,
     1407, 1448, 1438, 1651, 1449, 1439, 1446, 1657, 1450, 1447, 1452, 1451,
     1459, 1453, 1461, 1473, 1465, 1454, 1462, 1474, 1455, 1463, 1468, 1467,
     1477, 1469, 1481, 1489]
  , [     1478, 1470, 1482, 1479, 1471, 1483, 1491, 1485, 1493, 1717, 1497, 1486,
     1494, 1718, 1487, 1495, 1500, 1499, 1506, 1501, 1508, 1507, 1512, 1502,
     1726, 1513, 1503, 1510, 1739, 1514, 1511, 1516, 1515, 1523, 1517, 1525,
     1832, 1529, 1518, 1526, 1755, 1519, 1527, 1532, 1531, 1768, 1533, 1843,
     1769, 1759, 1534, 1849, 1770, 1535, 1772, 1771, 1779, 1773, 1781, 1861,
     1785, 1774, 1782, 1862]
  , [     1775, 1783, 1788, 1787, 1867, 1789, 1869, 1877]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 456,
    maskSum lsU (getMask i) = i + 126 := by decide

theorem M_ok : ∀ i ∈ Finset.range 456,
    maskSum lsU (getMask i) = i + 126 := by
  intro i hi
  have hi' : i < 456 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 126 ≤ n → n ≤ 581 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 126), ?_⟩
  have h := M_ok (n - 126) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 126 ≤ n → n + 126 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 126 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 126 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (126 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base371112
