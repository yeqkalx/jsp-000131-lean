import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 7, 18}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 7, 18}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `480` entries for the `12` smallest labels of the row; the remaining
`25` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·270 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base36718

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 7, 18}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 270

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (7, 1), (3, 2), (18, 1),
   (3, 3), (6, 2), (7, 2), (3, 4), (6, 3),
   (3, 5), (18, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (7, 1), (3, 2), (18, 1),
   (3, 3), (6, 2), (7, 2), (3, 4), (6, 3),
   (3, 5), (18, 2), (7, 3), (3, 6), (6, 4),
   (3, 7), (7, 4), (18, 3), (3, 8), (6, 5),
   (7, 5), (3, 9), (6, 6), (3, 10), (18, 4),
   (7, 6), (3, 11), (6, 7), (3, 12), (7, 7),
   (3, 13), (6, 8), (18, 5), (3, 14), (7, 8),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 749 + 270 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     563, 565, 644, 569, 566, 645, 570, 567, 646, 571, 573, 647,
     601, 574, 653, 602, 575, 654, 603, 605, 655, 617, 606, 661,
     618, 607, 662, 619, 621, 663, 625, 622, 669, 626, 623, 670,
     627, 629, 671, 633, 630, 685, 634, 631, 686, 635, 637, 687,
     785, 638, 693, 786, 639, 694, 787, 698, 695, 793, 699, 701,
     794, 729, 702, 795]
  , [     730, 703, 809, 731, 733, 810, 745, 734, 811, 746, 735, 817,
     747, 749, 818, 753, 750, 819, 754, 751, 825, 755, 757, 826,
     761, 758, 827, 762, 759, 857, 763, 765, 858, 831, 766, 859,
     861, 767, 873, 862, 917, 874, 863, 918, 875, 877, 919, 881,
     878, 925, 882, 879, 926, 883, 885, 927, 889, 886, 941, 890,
     887, 942, 891, 893]
  , [     943, 1385, 894, 949, 1386, 895, 950, 1387, 954, 951, 1393, 955,
     957, 1394, 985, 958, 1395, 986, 959, 1401, 987, 989, 1402, 1001,
     990, 1403, 1002, 991, 2321, 1003, 1005, 2322, 1009, 1006, 2323, 1010,
     1007, 2329, 1011, 1013, 2330, 1017, 1014, 2331, 1018, 1015, 2345, 1019,
     1021, 2346, 1513, 1022, 2347, 1514, 1023, 2353, 1515, 1517, 2354, 1521,
     1518, 1536, 1522, 1519]
  , [     1537, 1523, 1525, 1538, 1529, 1526, 1539, 1530, 1527, 1545, 1531, 1533,
     1546, 1543, 1534, 1547, 1549, 1535, 1553, 1550, 2453, 1554, 1551, 2454,
     1555, 1557, 2455, 1561, 1558, 2461, 1562, 1559, 2462, 1563, 1565, 2463,
     1577, 1566, 2477, 1578, 1567, 2478, 1579, 1581, 2479, 1585, 1582, 2485,
     1586, 1583, 2486, 1587, 1589, 1668, 1593, 1590, 1669, 1594, 1591, 1670,
     1595, 1597, 1671, 1625]
  , [     1598, 1677, 1626, 1599, 1678, 1627, 1629, 1679, 1641, 1630, 1685, 1642,
     1631, 1686, 1643, 1645, 1687, 1649, 1646, 1693, 1650, 1647, 1694, 1651,
     1653, 1695, 1657, 1654, 1709, 1658, 1655, 1710, 1659, 1661, 1711, 1809,
     1662, 1717, 1810, 1663, 1718, 1811, 1722, 1719, 1817, 1723, 1725, 1818,
     1753, 1726, 1819, 1754, 1727, 1833, 1755, 1757, 1834, 1769, 1758, 1835,
     1770, 1759, 1841, 1771]
  , [     1773, 1842, 1777, 1774, 1843, 1778, 1775, 1849, 1779, 1781, 1850, 1785,
     1782, 1851, 1786, 1783, 1881, 1787, 1789, 1882, 1855, 1790, 1883, 1885,
     1791, 1897, 1886, 1941, 1898, 1887, 1942, 1899, 1901, 1943, 1905, 1902,
     1949, 1906, 1903, 1950, 1907, 1909, 1951, 1913, 1910, 1965, 1914, 1911,
     1966, 1915, 1917, 1967, 2833, 1918, 1973, 2834, 1919, 1974, 2835, 1978,
     1975, 2841, 1979, 1981]
  , [     2842, 2009, 1982, 2843, 2010, 1983, 2857, 2011, 2013, 2858, 2025, 2014,
     2859, 2026, 2015, 2865, 2027, 2029, 2866, 2033, 2030, 2867, 2034, 2031,
     2873, 2035, 2037, 2874, 2041, 2038, 2875, 2042, 2039, 2905, 2043, 2045,
     2906, 2879, 2046, 2907, 2909, 2047, 2921, 2910, 2965, 2922, 2911, 2966,
     2923, 2925, 2967, 2929, 2926, 2973, 2930, 2927, 2974, 2931, 2933, 2975,
     2937, 2934, 2989, 2938]
  , [     2935, 2990, 2939, 2941, 2991, 3433, 2942, 2997, 3434, 2943, 2998, 3435,
     3002, 2999, 3441, 3003, 3005, 3442, 3033, 3006, 3443, 3034, 3007, 3449,
     3035, 3037, 3450, 3049, 3038, 3451, 3050, 3039]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 480,
    maskSum lsU (getMask i) = i + 270 := by decide

theorem M_ok : ∀ i ∈ Finset.range 480,
    maskSum lsU (getMask i) = i + 270 := by
  intro i hi
  have hi' : i < 480 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 270 ≤ n → n ≤ 749 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 270), ?_⟩
  have h := M_ok (n - 270) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 270 ≤ n → n + 270 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 270 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 270 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (270 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base36718
