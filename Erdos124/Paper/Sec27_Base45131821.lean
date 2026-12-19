import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 13, 18, 21}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 13, 18, 21}` and the cutoff `k = 1` at the cap `Y = 67108864`.  The seed certificate is a
mask table with `481` entries for the `11` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·118 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base45131821

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 13, 18, 21}

/-- The cap. -/
def Y : ℕ := 67108864

/-- The edge of the seed interval. -/
def E : ℕ := 118

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (13, 1), (4, 2), (18, 1),
   (21, 1), (5, 2), (4, 3), (5, 3), (13, 2),
   (4, 4)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (13, 1), (4, 2), (18, 1),
   (21, 1), (5, 2), (4, 3), (5, 3), (13, 2),
   (4, 4), (18, 2), (21, 2), (5, 4), (4, 5),
   (13, 3), (5, 5), (4, 6), (18, 3), (21, 3),
   (5, 6), (4, 7), (13, 4), (4, 8), (5, 7),
   (18, 4), (21, 4), (4, 9), (13, 5), (5, 8),
   (4, 10), (18, 5), (5, 9), (21, 5), (4, 11),
   (13, 6), (5, 10), (4, 12), (18, 6), (5, 11),
   (13, 7)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 598 + 118 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     173, 174, 159, 182, 205, 175, 186, 183, 232, 207, 187, 215,
     233, 234, 188, 242, 259, 235, 189, 190, 260, 236, 221, 191,
     261, 237, 238, 223, 246, 263, 239, 250, 247, 290, 275, 251,
     268, 291, 276, 252, 269, 270, 277, 253, 254, 271, 282, 279,
     255, 298, 283, 306, 329, 299, 284, 307, 514, 300, 285, 286,
     515, 301, 302, 287]
  , [     310, 333, 303, 314, 311, 360, 335, 315, 343, 361, 362, 316,
     370, 546, 363, 317, 318, 547, 364, 349, 319, 526, 365, 366,
     351, 374, 538, 367, 378, 375, 402, 562, 379, 418, 403, 563,
     380, 419, 404, 542, 381, 382, 405, 406, 424, 383, 410, 407,
     425, 426, 411, 434, 457, 427, 412, 435, 626, 428, 413, 414,
     574, 429, 430, 415]
  , [     438, 461, 431, 442, 439, 488, 463, 443, 471, 489, 490, 444,
     498, 674, 491, 445, 446, 675, 492, 477, 447, 638, 493, 494,
     479, 502, 666, 495, 506, 503, 667, 690, 507, 683, 668, 691,
     508, 684, 669, 670, 509, 510, 686, 671, 694, 511, 687, 698,
     695, 744, 719, 699, 727, 745, 746, 700, 754, 771, 747, 701,
     702, 772, 748, 733]
  , [     703, 773, 749, 750, 735, 758, 775, 751, 762, 759, 802, 787,
     763, 780, 803, 788, 764, 781, 782, 789, 765, 766, 783, 794,
     791, 767, 810, 795, 818, 841, 811, 796, 819, 1170, 812, 797,
     798, 1171, 813, 814, 799, 822, 845, 815, 826, 823, 872, 847,
     827, 855, 873, 874, 828, 882, 1202, 875, 829, 830, 1203, 876,
     861, 831, 1182, 877]
  , [     878, 863, 886, 1206, 879, 890, 887, 914, 1256, 891, 930, 915,
     1257, 892, 931, 916, 1283, 893, 894, 917, 918, 936, 895, 922,
     919, 937, 938, 923, 946, 969, 939, 924, 947, 1314, 940, 925,
     926, 1315, 941, 942, 927, 950, 973, 943, 954, 951, 1000, 975,
     955, 983, 1001, 1002, 956, 1010, 1308, 1003, 957, 958, 1309, 1004,
     989, 959, 1326, 1005]
  , [     1006, 991, 1014, 1338, 1007, 1018, 1015, 1339, 1367, 1019, 1386, 1340,
     1394, 1020, 1387, 1341, 1342, 1021, 1022, 1373, 1343, 1550, 1023, 1390,
     1375, 1398, 1562, 1391, 1402, 1399, 1426, 1586, 1403, 1442, 1427, 1587,
     1404, 1443, 1428, 1566, 1405, 1406, 1429, 1430, 1448, 1407, 1434, 1431,
     1449, 1450, 1435, 1458, 1481, 1451, 1436, 1459, 1650, 1452, 1437, 1438,
     1598, 1453, 1454, 1439]
  , [     1462, 1485, 1455, 1466, 1463, 1512, 1487, 1467, 1495, 1513, 1514, 1468,
     1522, 1698, 1515, 1469, 1470, 1699, 1516, 1501, 1471, 1662, 1517, 1518,
     1503, 1526, 1690, 1519, 1530, 1527, 1691, 1714, 1531, 1707, 1692, 1715,
     1532, 1708, 1693, 1694, 1533, 1534, 1710, 1695, 1718, 1535, 1711, 1722,
     1719, 1768, 1743, 1723, 1751, 1769, 1770, 1724, 1778, 1795, 1771, 1725,
     1726, 1796, 1772, 1757]
  , [     1727, 1797, 1773, 1774, 1759, 1782, 1799, 1775, 1786, 1783, 1826, 1811,
     1787, 1804, 1827, 1812, 1788, 1805, 1806, 1813, 1789, 1790, 1807, 1818,
     1815, 1791, 1834, 1819, 1842, 1865, 1835, 1820, 1843]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 481,
    maskSum lsU (getMask i) = i + 118 := by decide

theorem M_ok : ∀ i ∈ Finset.range 481,
    maskSum lsU (getMask i) = i + 118 := by
  intro i hi
  have hi' : i < 481 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 118 ≤ n → n ≤ 598 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 118), ?_⟩
  have h := M_ok (n - 118) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 118 ≤ n → n + 118 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 118 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 118 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (118 : ℚ) - 1 ≤
      (67108864 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base45131821
