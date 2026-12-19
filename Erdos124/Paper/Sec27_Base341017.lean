import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 4, 10, 17}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 4, 10, 17}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `423` entries for the `11` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·76 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base341017

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 4, 10, 17}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 76

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (10, 1), (4, 2),
   (17, 1), (3, 3), (4, 3), (3, 4), (10, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (10, 1), (4, 2),
   (17, 1), (3, 3), (4, 3), (3, 4), (10, 2),
   (3, 5), (4, 4), (17, 2), (3, 6), (10, 3),
   (4, 5), (3, 7), (4, 6), (17, 3), (3, 8),
   (10, 4), (4, 7), (3, 9), (3, 10), (4, 8),
   (17, 4), (10, 5), (3, 11), (4, 9), (3, 12),
   (10, 6), (4, 10), (17, 5), (3, 13), (4, 11),
   (3, 14), (10, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 498 + 76 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     119, 123, 138, 124, 135, 139, 125, 126, 146, 162, 127, 142,
     163, 148, 143, 168, 149, 150, 154, 170, 151, 155, 171, 156,
     172, 178, 157, 158, 174, 202, 159, 175, 203, 181, 182, 186,
     226, 183, 187, 227, 188, 207, 232, 189, 190, 218, 234, 191,
     219, 235, 220, 236, 242, 221, 222, 238, 355, 223, 239, 360,
     245, 246, 250, 362]
  , [     247, 251, 363, 252, 364, 370, 253, 254, 366, 386, 255, 367,
     387, 373, 374, 378, 574, 375, 379, 394, 380, 391, 395, 381,
     382, 402, 418, 383, 398, 419, 404, 399, 424, 405, 406, 410,
     426, 407, 411, 427, 412, 428, 434, 413, 414, 430, 458, 415,
     431, 459, 437, 438, 442, 482, 439, 443, 483, 444, 463, 488,
     445, 446, 474, 490]
  , [     447, 475, 491, 476, 492, 498, 477, 478, 494, 695, 479, 495,
     700, 501, 502, 506, 702, 503, 507, 703, 508, 747, 732, 509,
     510, 733, 734, 511, 867, 735, 751, 872, 757, 758, 762, 874,
     759, 763, 875, 764, 876, 882, 765, 766, 878, 898, 767, 879,
     899, 885, 886, 890, 1030, 887, 891, 906, 892, 903, 907, 893,
     894, 914, 930, 895]
  , [     910, 931, 916, 911, 936, 917, 918, 922, 938, 919, 923, 939,
     924, 940, 946, 925, 926, 942, 970, 927, 943, 971, 949, 950,
     954, 994, 951, 955, 995, 956, 975, 1000, 957, 958, 986, 1002,
     959, 987, 1003, 988, 1004, 1010, 989, 990, 1006, 1135, 991, 1007,
     1142, 1013, 1014, 1018, 1147, 1015, 1019, 1159, 1020, 1149, 1150, 1021,
     1022, 1151, 1166, 1023]
  , [     1172, 1167, 1192, 1173, 1174, 1178, 1194, 1175, 1179, 1195, 1180, 1196,
     1202, 1181, 1182, 1198, 1226, 1183, 1199, 1227, 1205, 1206, 1210, 1250,
     1207, 1211, 1251, 1212, 1231, 1256, 1213, 1214, 1242, 1258, 1215, 1243,
     1259, 1244, 1260, 1266, 1245, 1246, 1262, 1379, 1247, 1263, 1384, 1269,
     1270, 1274, 1386, 1271, 1275, 1387, 1276, 1388, 1394, 1277, 1278, 1390,
     1410, 1279, 1391, 1411]
  , [     1397, 1398, 1402, 1598, 1399, 1403, 1418, 1404, 1415, 1419, 1405, 1406,
     1426, 1442, 1407, 1422, 1443, 1428, 1423, 1448, 1429, 1430, 1434, 1450,
     1431, 1435, 1451, 1436, 1452, 1458, 1437, 1438, 1454, 1482, 1439, 1455,
     1483, 1461, 1462, 1466, 1506, 1463, 1467, 1507, 1468, 1487, 1512, 1469,
     1470, 1498, 1514, 1471, 1499, 1515, 1500, 1516, 1522, 1501, 1502, 1518,
     1719, 1503, 1519, 1724]
  , [     1525, 1526, 1530, 1726, 1527, 1531, 1727, 1532, 1771, 1756, 1533, 1534,
     1757, 1758, 1535, 1891, 1759, 1775, 1896, 1781, 1782, 1786, 1898, 1783,
     1787, 1899, 1788, 1900, 1906, 1789, 1790, 1902, 1922, 1791, 1903, 1923,
     1909, 1910, 1914]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 423,
    maskSum lsU (getMask i) = i + 76 := by decide

theorem M_ok : ∀ i ∈ Finset.range 423,
    maskSum lsU (getMask i) = i + 76 := by
  intro i hi
  have hi' : i < 423 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 76 ≤ n → n ≤ 498 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 76), ?_⟩
  have h := M_ok (n - 76) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 76 ≤ n → n + 76 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 76 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 76 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (76 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

/-- A concrete instance: `D = {3, 4, 10, 17}`. -/
def D₁ : Finset ℕ := {3, 4, 10, 17}

theorem sigma_D₁ : ∑ d ∈ D₁, (d - 1 : ℚ)⁻¹ = 145 / 144 := by
  unfold D₁; norm_num

theorem B_D₁ : ∑ d ∈ D₁, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 721 / 144 := by
  unfold D₁; norm_num

theorem erdos124_D₁ : ∀ᶠ n in atTop, n ∈ ∑ d ∈ D₁, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_contains (D := D₁) (by decide) (by decide) ?_ ?_
  · rw [sigma_D₁]; norm_num
  · rw [B_D₁, sigma_D₁]; norm_num

end Erdos124.Paper.Base341017
