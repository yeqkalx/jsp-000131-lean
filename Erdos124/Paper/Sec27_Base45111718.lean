import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 11, 17, 18}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 11, 17, 18}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `485` entries for the `11` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·89 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base45111718

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 11, 17, 18}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 89

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (11, 1), (4, 2), (17, 1),
   (18, 1), (5, 2), (4, 3), (11, 2), (5, 3),
   (4, 4)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (11, 1), (4, 2), (17, 1),
   (18, 1), (5, 2), (4, 3), (11, 2), (5, 3),
   (4, 4), (17, 2), (18, 2), (5, 4), (4, 5),
   (11, 3), (5, 5), (4, 6), (17, 3), (18, 3),
   (11, 4), (5, 6), (4, 7), (4, 8), (5, 7),
   (17, 4), (18, 4), (11, 5), (4, 9), (5, 8),
   (4, 10), (17, 5), (11, 6), (18, 5), (5, 9),
   (4, 11), (5, 10)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 573 + 89 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     139, 147, 125, 126, 164, 194, 141, 127, 150, 166, 176, 143,
     151, 154, 170, 178, 198, 155, 171, 156, 172, 180, 210, 157,
     158, 174, 182, 204, 159, 175, 183, 186, 206, 214, 230, 187,
     207, 188, 218, 234, 242, 189, 190, 235, 220, 236, 191, 261,
     221, 222, 238, 246, 263, 223, 239, 247, 250, 267, 275, 268,
     251, 292, 252, 269]
  , [     270, 278, 253, 254, 271, 279, 282, 255, 306, 326, 283, 299,
     284, 300, 308, 338, 285, 286, 302, 310, 332, 287, 303, 311,
     314, 334, 342, 358, 315, 335, 316, 346, 362, 370, 317, 318,
     363, 348, 364, 319, 619, 349, 350, 366, 374, 605, 351, 367,
     375, 378, 416, 623, 391, 379, 402, 380, 647, 395, 403, 381,
     382, 420, 450, 397]
  , [     383, 406, 422, 432, 399, 407, 410, 426, 434, 454, 411, 427,
     412, 428, 436, 466, 413, 414, 430, 438, 460, 415, 431, 439,
     442, 462, 470, 486, 443, 463, 444, 474, 490, 498, 445, 446,
     491, 476, 492, 447, 747, 477, 478, 494, 502, 733, 479, 495,
     503, 506, 735, 751, 759, 507, 779, 508, 780, 763, 804, 509,
     510, 782, 790, 765]
  , [     511, 783, 791, 794, 767, 818, 838, 795, 811, 796, 812, 820,
     850, 797, 798, 814, 822, 844, 799, 815, 823, 826, 846, 854,
     870, 827, 847, 828, 858, 874, 882, 829, 830, 875, 860, 876,
     831, 1084, 861, 862, 878, 886, 1086, 863, 879, 887, 890, 928,
     1117, 903, 891, 914, 892, 1119, 907, 915, 893, 894, 932, 962,
     909, 895, 918, 934]
  , [     944, 911, 919, 922, 938, 946, 966, 923, 939, 924, 940, 948,
     978, 925, 926, 942, 950, 972, 927, 943, 951, 954, 974, 982,
     998, 955, 975, 956, 986, 1002, 1010, 957, 958, 1003, 988, 1004,
     959, 1212, 989, 990, 1006, 1014, 1214, 991, 1007, 1015, 1018, 1285,
     1245, 1246, 1019, 1270, 1020, 1247, 1263, 1271, 1021, 1022, 1299, 1292,
     1275, 1023, 1276, 1293]
  , [     1294, 1302, 1277, 1278, 1295, 1303, 1306, 1279, 1330, 1350, 1307, 1323,
     1308, 1324, 1332, 1362, 1309, 1310, 1326, 1334, 1356, 1311, 1327, 1335,
     1338, 1358, 1366, 1382, 1339, 1359, 1340, 1370, 1386, 1394, 1341, 1342,
     1387, 1372, 1388, 1343, 1643, 1373, 1374, 1390, 1398, 1629, 1375, 1391,
     1399, 1402, 1440, 1647, 1415, 1403, 1426, 1404, 1671, 1419, 1427, 1405,
     1406, 1444, 1474, 1421]
  , [     1407, 1430, 1446, 1456, 1423, 1431, 1434, 1450, 1458, 1478, 1435, 1451,
     1436, 1452, 1460, 1490, 1437, 1438, 1454, 1462, 1484, 1439, 1455, 1463,
     1466, 1486, 1494, 1510, 1467, 1487, 1468, 1498, 1514, 1522, 1469, 1470,
     1515, 1500, 1516, 1471, 1771, 1501, 1502, 1518, 1526, 1757, 1503, 1519,
     1527, 1530, 1759, 1775, 1783, 1531, 1803, 1532, 1804, 1787, 1828, 1533,
     1534, 1806, 1814, 1789]
  , [     1535, 1807, 1815, 1818, 1791, 1842, 1862, 1819, 1835, 1820, 1836, 1844,
     1874, 1821, 1822, 1838, 1846, 1868, 1823, 1839, 1847, 1850, 1870, 1878,
     1894, 1851, 1871, 1852, 1882, 1898, 1906, 1853, 1854, 1899, 1884, 1900,
     1855]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 485,
    maskSum lsU (getMask i) = i + 89 := by decide

theorem M_ok : ∀ i ∈ Finset.range 485,
    maskSum lsU (getMask i) = i + 89 := by
  intro i hi
  have hi' : i < 485 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 89 ≤ n → n ≤ 573 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 89), ?_⟩
  have h := M_ok (n - 89) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 89 ≤ n → n + 89 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 89 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 89 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (89 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base45111718
