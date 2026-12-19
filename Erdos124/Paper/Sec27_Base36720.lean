import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 7, 20}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 7, 20}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `519` entries for the `12` smallest labels of the row; the remaining
`25` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·261 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base36720

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 7, 20}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 261

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (7, 1), (3, 2), (20, 1),
   (3, 3), (6, 2), (7, 2), (3, 4), (6, 3),
   (3, 5), (7, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (7, 1), (3, 2), (20, 1),
   (3, 3), (6, 2), (7, 2), (3, 4), (6, 3),
   (3, 5), (7, 3), (20, 2), (3, 6), (6, 4),
   (3, 7), (7, 4), (3, 8), (6, 5), (20, 3),
   (7, 5), (3, 9), (6, 6), (3, 10), (7, 6),
   (20, 4), (3, 11), (6, 7), (3, 12), (7, 7),
   (3, 13), (6, 8), (20, 5), (3, 14), (7, 8),
   (6, 9), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 779 + 261 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     543, 557, 560, 585, 558, 561, 586, 559, 562, 564, 589, 563,
     565, 590, 569, 566, 591, 570, 567, 650, 571, 573, 651, 601,
     574, 612, 602, 575, 613, 603, 605, 614, 1073, 606, 615, 1074,
     607, 621, 624, 666, 622, 625, 667, 623, 626, 628, 670, 627,
     629, 671, 633, 630, 713, 634, 631, 714, 635, 637, 692, 717,
     638, 693, 718, 639]
  , [     694, 719, 698, 695, 793, 699, 701, 794, 729, 702, 740, 730,
     703, 741, 731, 733, 742, 799, 734, 743, 841, 735, 749, 752,
     815, 750, 753, 845, 751, 754, 756, 825, 755, 757, 826, 761,
     758, 827, 762, 759, 857, 763, 765, 858, 831, 766, 859, 861,
     767, 1261, 862, 871, 1262, 863, 877, 880, 922, 878, 881, 923,
     879, 882, 884, 926]
  , [     883, 885, 927, 889, 886, 969, 890, 887, 970, 891, 893, 948,
     973, 894, 949, 974, 895, 950, 975, 954, 951, 1393, 955, 957,
     1394, 985, 958, 996, 986, 959, 997, 987, 989, 998, 1399, 990,
     999, 1405, 991, 1005, 1008, 1461, 1006, 1009, 1462, 1007, 1010, 1012,
     2207, 1011, 1013, 2249, 1017, 1014, 1508, 1018, 1015, 1509, 1019, 1021,
     1510, 2254, 1022, 1511]
  , [     2255, 1023, 1517, 1520, 2235, 1518, 1521, 2265, 1519, 1522, 1524, 2239,
     1523, 1525, 2269, 1529, 1526, 2270, 1530, 1527, 2271, 1531, 1533, 2351,
     1547, 1534, 1552, 2287, 1535, 1553, 2361, 1551, 1554, 1556, 2297, 1555,
     1557, 2298, 1561, 1558, 1572, 1562, 1559, 1573, 1563, 1565, 1574, 2303,
     1566, 1575, 2407, 1567, 1581, 1584, 1609, 1582, 1585, 1610, 1583, 1586,
     1588, 1613, 1587, 1589]
  , [     1614, 1593, 1590, 1615, 1594, 1591, 1674, 1595, 1597, 1675, 1625, 1598,
     1636, 1626, 1599, 1637, 1627, 1629, 1638, 2487, 1630, 1639, 2493, 1631,
     1645, 1648, 1690, 1646, 1649, 1691, 1647, 1650, 1652, 1694, 1651, 1653,
     1695, 1657, 1654, 1737, 1658, 1655, 1738, 1659, 1661, 1716, 1741, 1662,
     1717, 1742, 1663, 1718, 1743, 1722, 1719, 1817, 1723, 1725, 1818, 1753,
     1726, 1764, 1754, 1727]
  , [     1765, 1755, 1757, 1766, 1823, 1758, 1767, 1865, 1759, 1773, 1776, 1839,
     1774, 1777, 1869, 1775, 1778, 1780, 1849, 1779, 1781, 1850, 1785, 1782,
     1851, 1786, 1783, 1881, 1787, 1789, 1882, 1855, 1790, 1883, 1885, 1791,
     2638, 1886, 1895, 2639, 1887, 1901, 1904, 1946, 1902, 1905, 1947, 1903,
     1906, 1908, 1950, 1907, 1909, 1951, 1913, 1910, 1993, 1914, 1911, 1994,
     1915, 1917, 1972, 1997]
  , [     1918, 1973, 1998, 1919, 1974, 1999, 1978, 1975, 2719, 1979, 1981, 2761,
     2009, 1982, 2020, 2010, 1983, 2021, 2011, 2013, 2022, 2766, 2014, 2023,
     2767, 2015, 2029, 2032, 2747, 2030, 2033, 2777, 2031, 2034, 2036, 2751,
     2035, 2037, 2781, 2041, 2038, 2782, 2042, 2039, 2783, 2043, 2045, 2863,
     2798, 2046, 2893, 2799, 2047, 2804, 2873, 2803, 2805, 2874, 2809, 2806,
     2875, 2810, 2807, 2905]
  , [     2811, 2813, 2906, 2879, 2814, 2907, 2909, 2815, 3309, 2910, 2919, 3310,
     2911, 2925, 2928, 2970, 2926, 2929, 2971, 2927, 2930, 2932, 2974, 2931,
     2933, 2975, 2937, 2934, 3017, 2938, 2935, 3018, 2939, 2941, 2996, 3021,
     2942, 2997, 3022, 2943, 2998, 3023, 3002, 2999, 3441, 3003, 3005, 3442,
     3033, 3006, 3044, 3034, 3007, 3045, 3035, 3037, 3046, 3447, 3038, 3047,
     3453, 3039, 3053, 3056]
  , [     3509, 3054, 3057, 3510, 3055, 3058, 3060]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 519,
    maskSum lsU (getMask i) = i + 261 := by decide

theorem M_ok : ∀ i ∈ Finset.range 519,
    maskSum lsU (getMask i) = i + 261 := by
  intro i hi
  have hi' : i < 519 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 261 ≤ n → n ≤ 779 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 261), ?_⟩
  have h := M_ok (n - 261) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 261 ≤ n → n + 261 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 261 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 261 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (261 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base36720
