import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 11, 18, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 11, 18, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `483` entries for the `11` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·91 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base45111819

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 11, 18, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 91

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (11, 1), (4, 2), (18, 1),
   (19, 1), (5, 2), (4, 3), (11, 2), (5, 3),
   (4, 4)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (11, 1), (4, 2), (18, 1),
   (19, 1), (5, 2), (4, 3), (11, 2), (5, 3),
   (4, 4), (18, 2), (19, 2), (5, 4), (4, 5),
   (11, 3), (5, 5), (4, 6), (18, 3), (19, 3),
   (11, 4), (5, 6), (4, 7), (4, 8), (5, 7),
   (18, 4), (19, 4), (11, 5), (4, 9), (5, 8),
   (4, 10), (11, 6), (18, 5), (5, 9), (19, 5),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 573 + 91 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     140, 163, 125, 126, 141, 142, 149, 127, 166, 143, 176, 151,
     154, 170, 177, 178, 155, 171, 156, 172, 209, 180, 157, 158,
     174, 181, 182, 159, 175, 205, 183, 186, 214, 230, 207, 187,
     215, 188, 234, 241, 242, 189, 190, 220, 236, 261, 191, 221,
     222, 238, 245, 246, 223, 239, 290, 247, 250, 268, 291, 276,
     251, 269, 252, 277]
  , [     278, 294, 253, 254, 279, 282, 298, 255, 306, 283, 299, 284,
     300, 337, 308, 285, 286, 302, 309, 310, 287, 303, 333, 311,
     314, 342, 358, 335, 315, 343, 316, 362, 369, 370, 317, 318,
     348, 364, 573, 319, 349, 350, 366, 373, 374, 351, 367, 629,
     375, 378, 391, 394, 401, 379, 418, 380, 657, 396, 419, 381,
     382, 397, 398, 405]
  , [     383, 422, 399, 432, 407, 410, 426, 433, 434, 411, 427, 412,
     428, 465, 436, 413, 414, 430, 437, 438, 415, 431, 461, 439,
     442, 470, 486, 463, 443, 471, 444, 490, 497, 498, 445, 446,
     476, 492, 701, 447, 477, 478, 494, 501, 502, 479, 495, 757,
     503, 506, 751, 802, 759, 507, 780, 508, 788, 763, 781, 509,
     510, 790, 806, 765]
  , [     511, 791, 794, 810, 767, 818, 795, 811, 796, 812, 849, 820,
     797, 798, 814, 821, 822, 799, 815, 845, 823, 826, 854, 870,
     847, 827, 855, 828, 874, 881, 882, 829, 830, 860, 876, 1083,
     831, 861, 862, 878, 885, 886, 863, 879, 1132, 887, 890, 903,
     906, 913, 891, 930, 892, 1135, 908, 931, 893, 894, 909, 910,
     917, 895, 934, 911]
  , [     944, 919, 922, 938, 945, 946, 923, 939, 924, 940, 977, 948,
     925, 926, 942, 949, 950, 927, 943, 973, 951, 954, 982, 998,
     975, 955, 983, 956, 1002, 1009, 1010, 957, 958, 988, 1004, 1211,
     959, 989, 990, 1006, 1013, 1014, 991, 1007, 1260, 1015, 1018, 1245,
     1246, 1262, 1019, 1270, 1020, 1263, 1314, 1271, 1021, 1022, 1315, 1300,
     1275, 1023, 1276, 1301]
  , [     1302, 1318, 1277, 1278, 1303, 1306, 1322, 1279, 1330, 1307, 1323, 1308,
     1324, 1361, 1332, 1309, 1310, 1326, 1333, 1334, 1311, 1327, 1357, 1335,
     1338, 1366, 1382, 1359, 1339, 1367, 1340, 1386, 1393, 1394, 1341, 1342,
     1372, 1388, 1597, 1343, 1373, 1374, 1390, 1397, 1398, 1375, 1391, 1653,
     1399, 1402, 1415, 1418, 1425, 1403, 1442, 1404, 1681, 1420, 1443, 1405,
     1406, 1421, 1422, 1429]
  , [     1407, 1446, 1423, 1456, 1431, 1434, 1450, 1457, 1458, 1435, 1451, 1436,
     1452, 1489, 1460, 1437, 1438, 1454, 1461, 1462, 1439, 1455, 1485, 1463,
     1466, 1494, 1510, 1487, 1467, 1495, 1468, 1514, 1521, 1522, 1469, 1470,
     1500, 1516, 1725, 1471, 1501, 1502, 1518, 1525, 1526, 1503, 1519, 1781,
     1527, 1530, 1775, 1826, 1783, 1531, 1804, 1532, 1812, 1787, 1805, 1533,
     1534, 1814, 1830, 1789]
  , [     1535, 1815, 1818, 1834, 1791, 1842, 1819, 1835, 1820, 1836, 1873, 1844,
     1821, 1822, 1838, 1845, 1846, 1823, 1839, 1869, 1847, 1850, 1878, 1894,
     1871, 1851, 1879, 1852, 1898, 1905, 1906, 1853, 1854, 1884, 1900]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 483,
    maskSum lsU (getMask i) = i + 91 := by decide

theorem M_ok : ∀ i ∈ Finset.range 483,
    maskSum lsU (getMask i) = i + 91 := by
  intro i hi
  have hi' : i < 483 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 91 ≤ n → n ≤ 573 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 91), ?_⟩
  have h := M_ok (n - 91) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 91 ≤ n → n + 91 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 91 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 91 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (91 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base45111819
