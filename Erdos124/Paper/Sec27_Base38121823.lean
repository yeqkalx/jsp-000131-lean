import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 12, 18, 23}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 12, 18, 23}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `459` entries for the `11` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·87 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38121823

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 12, 18, 23}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 87

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (12, 1), (18, 1),
   (23, 1), (3, 3), (8, 2), (3, 4), (12, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (12, 1), (18, 1),
   (23, 1), (3, 3), (8, 2), (3, 4), (12, 2),
   (3, 5), (18, 2), (8, 3), (23, 2), (3, 6),
   (12, 3), (3, 7), (8, 4), (18, 3), (3, 8),
   (23, 3), (3, 9), (12, 4), (8, 5), (3, 10),
   (18, 4), (3, 11), (12, 5), (8, 6), (23, 4),
   (3, 12), (3, 13), (18, 5), (8, 7), (12, 6),
   (3, 14), (23, 5), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 545 + 87 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     139, 119, 124, 146, 123, 125, 142, 149, 162, 143, 126, 163,
     150, 127, 263, 151, 156, 166, 155, 157, 167, 172, 208, 171,
     158, 204, 178, 159, 205, 174, 181, 212, 175, 185, 213, 182,
     207, 217, 183, 188, 299, 187, 189, 220, 230, 219, 221, 190,
     236, 303, 191, 222, 310, 242, 223, 311, 238, 245, 315, 239,
     249, 358, 246, 349]
  , [     318, 247, 252, 319, 251, 253, 370, 351, 521, 366, 254, 390,
     367, 255, 391, 374, 523, 395, 375, 380, 402, 379, 381, 398,
     405, 418, 399, 382, 419, 406, 383, 535, 407, 412, 422, 411,
     413, 423, 428, 464, 427, 414, 460, 434, 415, 461, 430, 437,
     468, 431, 441, 469, 438, 463, 473, 439, 444, 571, 443, 445,
     476, 486, 475, 477]
  , [     446, 492, 575, 447, 478, 626, 498, 479, 622, 494, 501, 623,
     495, 505, 630, 502, 651, 631, 503, 508, 635, 507, 509, 661,
     674, 655, 638, 510, 662, 639, 511, 663, 668, 678, 667, 669,
     679, 684, 720, 683, 670, 716, 690, 671, 717, 686, 693, 724,
     687, 697, 725, 694, 719, 729, 695, 700, 811, 699, 701, 732,
     742, 731, 733, 702]
  , [     748, 815, 703, 734, 822, 754, 735, 823, 750, 757, 827, 751,
     761, 870, 758, 861, 830, 759, 764, 831, 763, 765, 882, 863,
     1113, 878, 766, 902, 879, 767, 903, 886, 1115, 907, 887, 892,
     914, 891, 893, 910, 917, 930, 911, 894, 931, 918, 895, 1145,
     919, 924, 934, 923, 925, 935, 940, 976, 939, 926, 972, 946,
     927, 973, 942, 949]
  , [     980, 943, 953, 981, 950, 975, 985, 951, 956, 1232, 955, 957,
     988, 998, 987, 989, 958, 1004, 1236, 959, 990, 1237, 1010, 991,
     1241, 1006, 1013, 1323, 1007, 1017, 1244, 1014, 1243, 1245, 1015, 1020,
     1327, 1019, 1021, 1334, 1266, 1247, 1335, 1022, 1269, 1339, 1023, 1273,
     1382, 1270, 1373, 1342, 1271, 1276, 1343, 1275, 1277, 1394, 1375, 1545,
     1390, 1278, 1414, 1391]
  , [     1279, 1415, 1398, 1547, 1419, 1399, 1404, 1426, 1403, 1405, 1422, 1429,
     1442, 1423, 1406, 1443, 1430, 1407, 1559, 1431, 1436, 1446, 1435, 1437,
     1447, 1452, 1488, 1451, 1438, 1484, 1458, 1439, 1485, 1454, 1461, 1492,
     1455, 1465, 1493, 1462, 1487, 1497, 1463, 1468, 1595, 1467, 1469, 1500,
     1510, 1499, 1501, 1470, 1516, 1599, 1471, 1502, 1650, 1522, 1503, 1646,
     1518, 1525, 1647, 1519]
  , [     1529, 1654, 1526, 1675, 1655, 1527, 1532, 1659, 1531, 1533, 1685, 1698,
     1679, 1662, 1534, 1686, 1663, 1535, 1687, 1692, 1702, 1691, 1693, 1703,
     1708, 1744, 1707, 1694, 1740, 1714, 1695, 1741, 1710, 1717, 1748, 1711,
     1721, 1749, 1718, 1743, 1753, 1719, 1724, 1835, 1723, 1725, 1756, 1766,
     1755, 1757, 1726, 1772, 1839, 1727, 1758, 1846, 1778, 1759, 1847, 1774,
     1781, 1851, 1775, 1785]
  , [     1894, 1782, 1885, 1854, 1783, 1788, 1855, 1787, 1789, 1906, 1887]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 459,
    maskSum lsU (getMask i) = i + 87 := by decide

theorem M_ok : ∀ i ∈ Finset.range 459,
    maskSum lsU (getMask i) = i + 87 := by
  intro i hi
  have hi' : i < 459 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 87 ≤ n → n ≤ 545 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 87), ?_⟩
  have h := M_ok (n - 87) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 87 ≤ n → n + 87 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 87 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 87 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (87 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base38121823
