import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 14, 21, 29}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 14, 21, 29}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `585` entries for the `12` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·219 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base37142129

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 14, 21, 29}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 219

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (14, 1), (21, 1),
   (3, 3), (29, 1), (7, 2), (3, 4), (14, 2),
   (3, 5), (7, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (14, 1), (21, 1),
   (3, 3), (29, 1), (7, 2), (3, 4), (14, 2),
   (3, 5), (7, 3), (21, 2), (3, 6), (29, 2),
   (3, 7), (7, 4), (14, 3), (3, 8), (21, 3),
   (7, 5), (3, 9), (29, 3), (14, 4), (3, 10),
   (7, 6), (3, 11), (21, 4), (3, 12), (14, 5),
   (29, 4), (7, 7), (3, 13), (21, 5), (3, 14),
   (7, 8), (14, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 803 + 219 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     495, 523, 504, 525, 502, 505, 576, 503, 531, 506, 527, 508,
     507, 548, 509, 537, 549, 535, 510, 538, 550, 511, 539, 551,
     541, 554, 640, 556, 542, 588, 557, 543, 562, 608, 558, 563,
     590, 559, 645, 568, 610, 566, 569, 598, 567, 613, 570, 616,
     572, 571, 604, 573, 615, 605, 618, 574, 620, 606, 575, 621,
     607, 626, 676, 622]
  , [     627, 677, 623, 680, 632, 678, 630, 633, 679, 631, 682, 634,
     684, 636, 635, 685, 637, 690, 736, 686, 638, 718, 687, 639,
     696, 738, 694, 697, 726, 695, 741, 698, 744, 700, 699, 732,
     701, 743, 733, 746, 702, 748, 734, 703, 749, 735, 754, 813,
     750, 755, 864, 751, 819, 760, 815, 758, 761, 866, 759, 825,
     762, 823, 764, 763]
  , [     872, 765, 827, 860, 829, 766, 861, 874, 767, 876, 862, 831,
     877, 863, 882, 932, 878, 883, 933, 879, 936, 888, 934, 886,
     889, 935, 887, 938, 890, 940, 892, 891, 941, 893, 946, 992,
     942, 894, 974, 943, 895, 952, 994, 950, 953, 982, 951, 997,
     954, 1000, 956, 955, 988, 957, 999, 989, 1002, 958, 1004, 990,
     959, 1005, 991, 1010]
  , [     1395, 1006, 1011, 1448, 1007, 1446, 1016, 1401, 1014, 1017, 1450, 1015,
     1452, 1018, 1403, 1020, 1019, 1458, 1021, 1454, 1406, 1486, 1022, 1407,
     1464, 1023, 1462, 1465, 1494, 1463, 1509, 1466, 1512, 1468, 1467, 1500,
     1469, 1511, 1501, 1514, 1470, 1516, 1502, 1471, 1517, 1503, 1522, 1543,
     1518, 1523, 2234, 1519, 1547, 1528, 1549, 1526, 1529, 1600, 1527, 1555,
     1530, 1551, 1532, 1531]
  , [     1572, 1533, 1561, 1573, 1559, 1534, 1562, 1574, 1535, 1563, 1575, 1565,
     1578, 1664, 1580, 1566, 1612, 1581, 1567, 1586, 1632, 1582, 1587, 1614,
     1583, 1669, 1592, 1634, 1590, 1593, 1622, 1591, 1637, 1594, 1640, 1596,
     1595, 1628, 1597, 1639, 1629, 1642, 1598, 1644, 1630, 1599, 1645, 1631,
     1650, 1700, 1646, 1651, 1701, 1647, 1704, 1656, 1702, 1654, 1657, 1703,
     1655, 1706, 1658, 1708]
  , [     1660, 1659, 1709, 1661, 1714, 1760, 1710, 1662, 1742, 1711, 1663, 1720,
     1762, 1718, 1721, 1750, 1719, 1765, 1722, 1768, 1724, 1723, 1756, 1725,
     1767, 1757, 1770, 1726, 1772, 1758, 1727, 1773, 1759, 1778, 1837, 1774,
     1779, 1888, 1775, 1843, 1784, 1839, 1782, 1785, 1890, 1783, 1849, 1786,
     1847, 1788, 1787, 1896, 1789, 1851, 1884, 1853, 1790, 1885, 1898, 1791,
     1900, 1886, 1855, 1901]
  , [     1887, 1906, 1956, 1902, 1907, 1957, 1903, 1960, 1912, 1958, 1910, 1913,
     1959, 1911, 1962, 1914, 1964, 1916, 1915, 1965, 1917, 1970, 2016, 1966,
     1918, 1998, 1967, 1919, 1976, 2018, 1974, 1977, 2006, 1975, 2021, 1978,
     2024, 1980, 1979, 2012, 1981, 2023, 2013, 2026, 1982, 2028, 2014, 1983,
     2029, 2015, 2034, 2774, 2030, 2035, 2746, 2031, 2748, 2040, 2780, 2038,
     2041, 2781, 2039, 2750]
  , [     2042, 2782, 2044, 2043, 2783, 2045, 2861, 2798, 2803, 2046, 2799, 2867,
     2047, 2863, 2806, 2809, 2914, 2807, 2873, 2810, 2871, 2812, 2811, 2920,
     2813, 2875, 2908, 2877, 2814, 2909, 2922, 2815, 2924, 2910, 2879, 2925,
     2911, 2930, 2980, 2926, 2931, 2981, 2927, 2984, 2936, 2982, 2934, 2937,
     2983, 2935, 2986, 2938, 2988, 2940, 2939, 2989, 2941, 2994, 3040, 2990,
     2942, 3022, 2991, 2943]
  , [     3000, 3042, 2998, 3001, 3030, 2999, 3045, 3002, 3048, 3004, 3003, 3036,
     3005, 3047, 3037, 3050, 3006, 3052, 3038, 3007, 3053, 3039, 3058, 3443,
     3054, 3059, 3496, 3055, 3494, 3064, 3449, 3062, 3065, 3498, 3063, 3500,
     3066, 3451, 3068, 3067, 3506, 3069, 3502, 3454, 3534, 3070, 3455, 3512,
     3071, 3510, 3513, 3542, 3511, 3557, 3514, 3560, 3516, 3515, 3548, 3517,
     3559, 3549, 3562, 3518]
  , [     3564, 3550, 3519, 3565, 3551, 3570, 3591, 3566, 3571]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 585,
    maskSum lsU (getMask i) = i + 219 := by decide

theorem M_ok : ∀ i ∈ Finset.range 585,
    maskSum lsU (getMask i) = i + 219 := by
  intro i hi
  have hi' : i < 585 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 219 ≤ n → n ≤ 803 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 219), ?_⟩
  have h := M_ok (n - 219) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 219 ≤ n → n + 219 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 219 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 219 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (219 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base37142129
