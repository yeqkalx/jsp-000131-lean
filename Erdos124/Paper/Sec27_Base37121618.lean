import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 12, 16, 18}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 12, 16, 18}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `452` entries for the `11` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·79 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base37121618

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 12, 16, 18}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 79

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (12, 1), (16, 1),
   (18, 1), (3, 3), (7, 2), (3, 4), (12, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (12, 1), (16, 1),
   (18, 1), (3, 3), (7, 2), (3, 4), (12, 2),
   (3, 5), (16, 2), (18, 2), (7, 3), (3, 6),
   (12, 3), (3, 7), (7, 4), (16, 3), (18, 3),
   (3, 8), (7, 5), (3, 9), (12, 4), (3, 10),
   (16, 4), (18, 4), (7, 6), (3, 11), (12, 5),
   (3, 12), (7, 7), (16, 5), (3, 13), (18, 5),
   (12, 6), (3, 14), (7, 8), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 530 + 79 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     165, 119, 150, 124, 123, 151, 125, 156, 155, 172, 126, 178,
     173, 127, 158, 224, 174, 159, 204, 175, 182, 205, 212, 183,
     228, 188, 187, 229, 189, 214, 233, 230, 190, 271, 220, 191,
     236, 221, 242, 237, 244, 222, 285, 238, 223, 308, 239, 246,
     302, 287, 247, 303, 252, 251, 340, 253, 356, 316, 315, 254,
     317, 342, 255, 358]
  , [     318, 512, 348, 319, 364, 349, 370, 365, 372, 350, 402, 366,
     351, 403, 367, 374, 521, 421, 375, 406, 380, 379, 407, 381,
     412, 411, 428, 382, 434, 429, 383, 414, 480, 430, 415, 460,
     431, 438, 461, 468, 439, 484, 444, 443, 485, 445, 470, 489,
     486, 446, 559, 476, 447, 492, 477, 498, 493, 500, 478, 573,
     494, 479, 614, 495]
  , [     502, 604, 575, 503, 605, 508, 507, 628, 509, 658, 622, 607,
     510, 623, 630, 511, 677, 631, 662, 636, 635, 663, 637, 668,
     667, 684, 638, 690, 685, 639, 670, 736, 686, 671, 716, 687,
     694, 717, 724, 695, 740, 700, 699, 741, 701, 726, 745, 742,
     702, 783, 732, 703, 748, 733, 754, 749, 756, 734, 797, 750,
     735, 820, 751, 758]
  , [     814, 799, 759, 815, 764, 763, 852, 765, 868, 828, 827, 766,
     829, 854, 767, 870, 830, 1120, 860, 831, 876, 861, 882, 877,
     884, 862, 914, 878, 863, 915, 879, 886, 1129, 933, 887, 918,
     892, 891, 919, 893, 924, 923, 940, 894, 946, 941, 895, 926,
     992, 942, 927, 972, 943, 950, 973, 980, 951, 996, 956, 955,
     997, 957, 982, 1001]
  , [     998, 958, 1248, 988, 959, 1004, 989, 1010, 1005, 1012, 990, 1252,
     1006, 991, 1253, 1007, 1014, 1257, 1254, 1015, 1295, 1020, 1019, 1260,
     1021, 1266, 1261, 1268, 1022, 1309, 1262, 1023, 1332, 1263, 1270, 1326,
     1311, 1271, 1327, 1276, 1275, 1364, 1277, 1380, 1340, 1339, 1278, 1341,
     1366, 1279, 1382, 1342, 1536, 1372, 1343, 1388, 1373, 1394, 1389, 1396,
     1374, 1426, 1390, 1375]
  , [     1427, 1391, 1398, 1545, 1445, 1399, 1430, 1404, 1403, 1431, 1405, 1436,
     1435, 1452, 1406, 1458, 1453, 1407, 1438, 1504, 1454, 1439, 1484, 1455,
     1462, 1485, 1492, 1463, 1508, 1468, 1467, 1509, 1469, 1494, 1513, 1510,
     1470, 1583, 1500, 1471, 1516, 1501, 1522, 1517, 1524, 1502, 1597, 1518,
     1503, 1638, 1519, 1526, 1628, 1599, 1527, 1629, 1532, 1531, 1652, 1533,
     1682, 1646, 1631, 1534]
  , [     1647, 1654, 1535, 1701, 1655, 1686, 1660, 1659, 1687, 1661, 1692, 1691,
     1708, 1662, 1714, 1709, 1663, 1694, 1760, 1710, 1695, 1740, 1711, 1718,
     1741, 1748, 1719, 1764, 1724, 1723, 1765, 1725, 1750, 1769, 1766, 1726,
     1807, 1756, 1727, 1772, 1757, 1778, 1773, 1780, 1758, 1821, 1774, 1759,
     1844, 1775, 1782, 1838, 1823, 1783, 1839, 1788, 1787, 1876, 1789, 1892,
     1852, 1851, 1790, 1853]
  , [     1878, 1791, 1894, 1854]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 452,
    maskSum lsU (getMask i) = i + 79 := by decide

theorem M_ok : ∀ i ∈ Finset.range 452,
    maskSum lsU (getMask i) = i + 79 := by
  intro i hi
  have hi' : i < 452 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 79 ≤ n → n ≤ 530 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 79), ?_⟩
  have h := M_ok (n - 79) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 79 ≤ n → n + 79 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 79 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 79 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (79 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base37121618
