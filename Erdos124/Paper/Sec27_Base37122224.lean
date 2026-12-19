import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 12, 22, 24}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 12, 22, 24}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `482` entries for the `11` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·70 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base37122224

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 12, 22, 24}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 70

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (12, 1), (22, 1),
   (24, 1), (3, 3), (7, 2), (3, 4), (12, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (12, 1), (22, 1),
   (24, 1), (3, 3), (7, 2), (3, 4), (12, 2),
   (3, 5), (7, 3), (22, 2), (24, 2), (3, 6),
   (12, 3), (3, 7), (7, 4), (3, 8), (22, 3),
   (24, 3), (7, 5), (3, 9), (12, 4), (3, 10),
   (7, 6), (3, 11), (22, 4), (12, 5), (24, 4),
   (3, 12), (7, 7), (3, 13), (12, 6), (3, 14),
   (22, 5), (7, 8), (24, 5), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 551 + 70 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     61, 91, 108, 93, 62, 109, 113, 63, 146, 110, 95, 147,
     111, 115, 257, 117, 153, 150, 121, 118, 151, 201, 119, 155,
     124, 123, 265, 125, 177, 158, 205, 126, 159, 225, 127, 179,
     273, 181, 211, 228, 185, 182, 229, 217, 183, 233, 188, 187,
     281, 189, 219, 236, 221, 190, 237, 241, 191, 285, 238, 223,
     305, 239, 243, 302]
  , [     245, 353, 303, 249, 246, 309, 339, 247, 313, 252, 251, 345,
     253, 361, 316, 315, 254, 317, 347, 255, 349, 318, 365, 369,
     319, 402, 366, 351, 403, 367, 371, 524, 373, 409, 406, 377,
     374, 407, 457, 375, 411, 380, 379, 548, 381, 433, 414, 461,
     382, 415, 481, 383, 435, 540, 437, 467, 484, 441, 438, 485,
     473, 439, 489, 444]
  , [     443, 559, 445, 475, 492, 477, 446, 493, 497, 447, 601, 494,
     479, 572, 495, 499, 573, 501, 620, 605, 505, 502, 625, 575,
     503, 622, 508, 507, 623, 509, 769, 629, 665, 510, 633, 630,
     511, 713, 631, 667, 636, 635, 777, 637, 689, 670, 717, 638,
     671, 737, 639, 691, 785, 693, 723, 740, 697, 694, 741, 729,
     695, 745, 700, 699]
  , [     793, 701, 731, 748, 733, 702, 749, 753, 703, 797, 750, 735,
     817, 751, 755, 814, 757, 865, 815, 761, 758, 821, 851, 759,
     825, 764, 763, 857, 765, 873, 828, 827, 766, 829, 859, 767,
     861, 830, 877, 881, 831, 914, 878, 863, 915, 879, 883, 1129,
     885, 921, 918, 889, 886, 919, 969, 887, 923, 892, 891, 1170,
     893, 945, 926, 973]
  , [     894, 927, 993, 895, 947, 1145, 949, 979, 996, 953, 950, 997,
     985, 951, 1001, 956, 955, 1229, 957, 987, 1004, 989, 958, 1005,
     1009, 959, 1252, 1006, 991, 1253, 1007, 1011, 1257, 1013, 1211, 1305,
     1017, 1014, 1260, 1245, 1015, 1261, 1020, 1019, 1309, 1021, 1247, 1329,
     1263, 1022, 1326, 1269, 1023, 1327, 1273, 1270, 1333, 1363, 1271, 1337,
     1276, 1275, 1369, 1277]
  , [     1385, 1340, 1339, 1278, 1341, 1371, 1279, 1373, 1342, 1389, 1393, 1343,
     1426, 1390, 1375, 1427, 1391, 1395, 1548, 1397, 1433, 1430, 1401, 1398,
     1431, 1481, 1399, 1435, 1404, 1403, 1572, 1405, 1457, 1438, 1485, 1406,
     1439, 1505, 1407, 1459, 1564, 1461, 1491, 1508, 1465, 1462, 1509, 1497,
     1463, 1513, 1468, 1467, 1583, 1469, 1499, 1516, 1501, 1470, 1517, 1521,
     1471, 1625, 1518, 1503]
  , [     1596, 1519, 1523, 1597, 1525, 1644, 1629, 1529, 1526, 1649, 1599, 1527,
     1646, 1532, 1531, 1647, 1533, 1793, 1653, 1689, 1534, 1657, 1654, 1535,
     1737, 1655, 1691, 1660, 1659, 1801, 1661, 1713, 1694, 1741, 1662, 1695,
     1761, 1663, 1715, 1809, 1717, 1747, 1764, 1721, 1718, 1765, 1753, 1719,
     1769, 1724, 1723, 1817, 1725, 1755, 1772, 1757, 1726, 1773, 1777, 1727,
     1821, 1774, 1759, 1841]
  , [     1775, 1779, 1838, 1781, 1889, 1839, 1785, 1782, 1845, 1875, 1783, 1849,
     1788, 1787, 1881, 1789, 1897, 1852, 1851, 1790, 1853, 1883, 1791, 1885,
     1854, 1901, 1905, 1855, 1938, 1902, 1887, 1939, 1903, 1907]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 482,
    maskSum lsU (getMask i) = i + 70 := by decide

theorem M_ok : ∀ i ∈ Finset.range 482,
    maskSum lsU (getMask i) = i + 70 := by
  intro i hi
  have hi' : i < 482 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 70 ≤ n → n ≤ 551 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 70), ?_⟩
  have h := M_ok (n - 70) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 70 ≤ n → n + 70 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 70 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 70 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (70 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base37122224
