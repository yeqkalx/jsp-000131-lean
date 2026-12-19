import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 10, 14}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 10, 14}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `594` entries for the `11` smallest labels of the row; the remaining
`24` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·81 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base381014

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 10, 14}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 81

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (10, 1), (14, 1),
   (3, 3), (8, 2), (3, 4), (10, 2), (14, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (10, 1), (14, 1),
   (3, 3), (8, 2), (3, 4), (10, 2), (14, 2),
   (3, 5), (8, 3), (3, 6), (10, 3), (3, 7),
   (14, 3), (8, 4), (3, 8), (10, 4), (3, 9),
   (8, 5), (14, 4), (3, 10), (10, 5), (3, 11),
   (8, 6), (3, 12), (14, 5), (10, 6), (3, 13),
   (8, 7), (3, 14), (14, 6), (10, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 674 + 81 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     70, 74, 76, 71, 75, 77, 84, 88, 83, 85, 78, 131,
     133, 79, 86, 90, 92, 87, 91, 93, 104, 99, 101, 105,
     94, 147, 149, 95, 106, 108, 103, 107, 109, 116, 120, 115,
     117, 110, 163, 165, 111, 118, 122, 124, 119, 123, 125, 167,
     171, 173, 180, 126, 179, 181, 127, 285, 296, 175, 182, 186,
     188, 183, 187, 189]
  , [     192, 300, 295, 193, 190, 308, 312, 191, 194, 196, 200, 195,
     197, 201, 208, 316, 311, 198, 202, 204, 199, 203, 205, 212,
     216, 211, 213, 206, 324, 328, 207, 214, 218, 220, 215, 219,
     221, 232, 227, 229, 233, 222, 340, 344, 223, 234, 236, 231,
     235, 237, 244, 248, 243, 245, 238, 349, 360, 239, 246, 250,
     252, 247, 251, 253]
  , [     362, 364, 359, 363, 254, 372, 376, 255, 373, 366, 419, 421,
     367, 374, 378, 380, 375, 379, 381, 423, 427, 429, 436, 382,
     435, 437, 383, 553, 542, 431, 438, 442, 444, 439, 443, 445,
     448, 564, 568, 449, 446, 558, 1026, 447, 450, 452, 456, 451,
     453, 457, 464, 576, 1034, 454, 458, 460, 455, 459, 461, 468,
     472, 467, 469, 462]
  , [     585, 592, 463, 470, 474, 476, 471, 475, 477, 488, 483, 485,
     489, 478, 590, 643, 479, 490, 492, 487, 491, 493, 500, 504,
     499, 501, 494, 617, 606, 495, 502, 506, 508, 503, 507, 509,
     621, 628, 632, 627, 510, 622, 675, 511, 623, 630, 634, 636,
     631, 635, 637, 679, 683, 685, 692, 638, 691, 693, 639, 797,
     808, 687, 694, 698]
  , [     700, 695, 699, 701, 704, 812, 807, 705, 702, 820, 824, 703,
     706, 708, 712, 707, 709, 713, 720, 828, 823, 710, 714, 716,
     711, 715, 717, 724, 728, 723, 725, 718, 836, 840, 719, 726,
     730, 732, 727, 731, 733, 744, 739, 741, 745, 734, 852, 856,
     735, 746, 748, 743, 747, 749, 756, 760, 755, 757, 750, 861,
     872, 751, 758, 762]
  , [     764, 759, 763, 765, 874, 876, 871, 875, 766, 884, 888, 767,
     885, 878, 931, 933, 879, 886, 890, 892, 887, 891, 893, 935,
     939, 941, 948, 894, 947, 949, 895, 1247, 1258, 943, 950, 954,
     956, 951, 955, 957, 960, 1262, 1373, 961, 958, 1270, 1274, 959,
     962, 964, 968, 963, 965, 969, 976, 1278, 1396, 966, 970, 972,
     967, 971, 973, 980]
  , [     984, 979, 981, 974, 1403, 1405, 975, 982, 986, 988, 983, 987,
     989, 1000, 995, 997, 1001, 990, 1466, 1468, 991, 1002, 1004, 999,
     1003, 1005, 1012, 1016, 1011, 1013, 1006, 1474, 1476, 1007, 1014, 1018,
     1020, 1015, 1019, 1021, 1478, 1482, 1484, 1479, 1022, 1485, 1492, 1023,
     1491, 1493, 1486, 1609, 1616, 1487, 1494, 1498, 1500, 1495, 1499, 1501,
     1512, 1507, 1509, 1513]
  , [     1502, 1614, 1667, 1503, 1514, 1516, 1511, 1515, 1517, 1524, 1528, 1523,
     1525, 1518, 1641, 1630, 1519, 1526, 1530, 1532, 1527, 1531, 1533, 1645,
     1652, 1656, 1651, 1534, 1646, 1699, 1535, 1647, 1654, 1658, 1660, 1655,
     1659, 1661, 1703, 1707, 1709, 1716, 1662, 1715, 1717, 1663, 1821, 1832,
     1711, 1718, 1722, 1724, 1719, 1723, 1725, 1728, 1836, 1831, 1729, 1726,
     1844, 1848, 1727, 1730]
  , [     1732, 1736, 1731, 1733, 1737, 1744, 1852, 1847, 1734, 1738, 1740, 1735,
     1739, 1741, 1748, 1752, 1747, 1749, 1742, 1860, 1864, 1743, 1750, 1754,
     1756, 1751, 1755, 1757, 1768, 1763, 1765, 1769, 1758, 1876, 1880, 1759,
     1770, 1772, 1767, 1771, 1773, 1780, 1784, 1779, 1781, 1774, 1885, 1896,
     1775, 1782, 1786, 1788, 1783, 1787, 1789, 1898, 1900, 1895, 1899, 1790,
     1908, 1912, 1791, 1909]
  , [     1902, 1955, 1957, 1903, 1910, 1914, 1916, 1911, 1915, 1917, 1959, 1963,
     1965, 1972, 1918, 1971, 1973, 1919]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 594,
    maskSum lsU (getMask i) = i + 81 := by decide

theorem M_ok : ∀ i ∈ Finset.range 594,
    maskSum lsU (getMask i) = i + 81 := by
  intro i hi
  have hi' : i < 594 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 81 ≤ n → n ≤ 674 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 81), ?_⟩
  have h := M_ok (n - 81) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 81 ≤ n → n + 81 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 81 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 81 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (81 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base381014
