import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 12, 16, 17, 20}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 12, 16, 17, 20}` and the cutoff `k = 1` at the cap `Y = 67108864`.  The seed certificate is a
mask table with `622` entries for the `12` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·248 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base312161720

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 12, 16, 17, 20}

/-- The cap. -/
def Y : ℕ := 67108864

/-- The edge of the seed interval. -/
def E : ℕ := 248

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (12, 1), (16, 1), (17, 1),
   (20, 1), (3, 3), (3, 4), (12, 2), (3, 5),
   (16, 2), (17, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (12, 1), (16, 1), (17, 1),
   (20, 1), (3, 3), (3, 4), (12, 2), (3, 5),
   (16, 2), (17, 2), (20, 2), (3, 6), (12, 3),
   (3, 7), (16, 3), (17, 3), (3, 8), (20, 3),
   (3, 9), (12, 4), (3, 10), (16, 4), (17, 4),
   (20, 4), (3, 11), (12, 5), (3, 12), (16, 5),
   (17, 5), (3, 13), (12, 6), (20, 5), (3, 14),
   (3, 15), (16, 6), (17, 6), (12, 7), (3, 16),
   (20, 6)]

theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide

theorem D₀_nonempty : D₀.Nonempty := by decide

theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ 17 := by decide

theorem bound_Y : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < Y → p.2 < 17 := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ 17 ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)
  have := pow_ge p.1 h1
  unfold labelWeight at h3
  omega

theorem labelsBelow_Y : labelsBelow D₀ 1 Y =
    (D₀ ×ˢ Finset.range 17).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < Y) :=
  labelsBelow_eq_of_range bound_Y (by decide)

theorem labelsBelow_eq : labelsBelow D₀ 1 Y = lsAll.toFinset := by
  rw [labelsBelow_Y]; decide

theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ 1 Y := by
  rw [labelsBelow_eq]; decide

theorem lsU_nodup : lsU.Nodup := by decide

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 869 + 248 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     383, 391, 394, 402, 448, 395, 403, 449, 397, 405, 408, 520,
     421, 409, 398, 406, 425, 399, 407, 410, 456, 423, 411, 434,
     465, 413, 435, 481, 429, 437, 440, 414, 459, 441, 415, 438,
     469, 431, 439, 442, 473, 462, 443, 489, 463, 445, 474, 565,
     487, 475, 498, 446, 477, 499, 447, 493, 501, 504, 478, 590,
     505, 479, 502, 573]
  , [     495, 503, 506, 603, 626, 507, 605, 627, 509, 621, 629, 632,
     606, 1114, 510, 607, 630, 511, 623, 631, 634, 642, 1133, 635,
     643, 1118, 637, 645, 648, 656, 2104, 649, 638, 646, 1154, 639,
     647, 650, 658, 704, 651, 659, 705, 653, 661, 664, 1158, 677,
     665, 654, 662, 681, 655, 663, 666, 712, 679, 667, 690, 721,
     669, 691, 737, 685]
  , [     693, 696, 670, 715, 697, 671, 694, 725, 687, 695, 698, 729,
     718, 699, 745, 719, 701, 730, 1183, 743, 731, 754, 702, 733,
     755, 703, 749, 757, 760, 734, 777, 761, 735, 758, 801, 751,
     759, 762, 832, 779, 763, 833, 781, 765, 792, 1247, 805, 793,
     782, 766, 809, 783, 767, 794, 840, 807, 795, 818, 849, 797,
     819, 865, 813, 821]
  , [     824, 798, 843, 825, 799, 822, 853, 815, 823, 826, 857, 846,
     827, 873, 847, 829, 858, 1311, 871, 859, 882, 830, 861, 883,
     831, 877, 885, 888, 862, 1370, 889, 863, 886, 1394, 879, 887,
     890, 898, 1389, 891, 899, 1374, 893, 901, 904, 912, 2360, 905,
     894, 902, 1410, 895, 903, 906, 914, 960, 907, 915, 961, 909,
     917, 920, 1414, 933]
  , [     921, 910, 918, 937, 911, 919, 922, 968, 935, 923, 946, 977,
     925, 947, 993, 941, 949, 952, 926, 971, 953, 927, 950, 981,
     943, 951, 954, 985, 974, 955, 1001, 975, 957, 986, 1439, 999,
     987, 1010, 958, 989, 1011, 959, 1005, 1013, 1016, 990, 1498, 1017,
     991, 1014, 1522, 1007, 1015, 1018, 1471, 1517, 1019, 1528, 1502, 1021,
     1529, 1503, 1526, 1597]
  , [     1519, 1022, 1530, 1627, 1023, 1531, 1629, 1651, 1533, 1645, 1653, 1656,
     1630, 2511, 1534, 1631, 1654, 1535, 1647, 1655, 1658, 1666, 2547, 1659,
     1667, 2549, 1661, 1669, 1672, 1680, 2527, 1673, 1662, 1670, 2551, 1663,
     1671, 1674, 1682, 1728, 1675, 1683, 1729, 1677, 1685, 1688, 3162, 1701,
     1689, 1678, 1686, 1705, 1679, 1687, 1690, 1736, 1703, 1691, 1714, 1745,
     1693, 1715, 1761, 1709]
  , [     1717, 1720, 1694, 1739, 1721, 1695, 1718, 1749, 1711, 1719, 1722, 1753,
     1742, 1723, 1769, 1743, 1725, 1754, 2702, 1767, 1755, 1778, 1726, 1757,
     1779, 1727, 1773, 1781, 1784, 1758, 1801, 1785, 1759, 1782, 1825, 1775,
     1783, 1786, 1856, 1803, 1787, 1857, 1805, 1789, 1816, 2766, 1829, 1817,
     1806, 1790, 1833, 1807, 1791, 1818, 1864, 1831, 1819, 1842, 1873, 1821,
     1843, 1889, 1837, 1845]
  , [     1848, 1822, 1867, 1849, 1823, 1846, 1877, 1839, 1847, 1850, 1881, 1870,
     1851, 1897, 1871, 1853, 1882, 2830, 1895, 1883, 1906, 1854, 1885, 1907,
     1855, 1901, 1909, 1912, 1886, 2867, 1913, 1887, 1910, 2872, 1903, 1911,
     1914, 1922, 2870, 1915, 1923, 2871, 1917, 1925, 1928, 1936, 2921, 1929,
     1918, 1926, 3359, 1919, 1927, 1930, 1938, 1984, 1931, 1939, 1985, 1933,
     1941, 1944, 3418, 1957]
  , [     1945, 1934, 1942, 1961, 1935, 1943, 1946, 1992, 1959, 1947, 1970, 2001,
     1949, 1971, 2017, 1965, 1973, 1976, 1950, 1995, 1977, 1951, 1974, 2005,
     1967, 1975, 1978, 2009, 1998, 1979, 2025, 1999, 1981, 2010, 2958, 2023,
     2011, 2034, 1982, 2013, 2035, 1983, 2029, 2037, 2040, 2014, 2995, 2041,
     2015, 2038, 3000, 2031, 2039, 2042, 2975, 2998, 2043, 2991, 2999, 2045,
     3033, 3022, 3003, 3049]
  , [     3023, 2046, 3034, 3487, 2047, 3035, 3058, 3006, 3037, 3059, 3007, 3053,
     3061, 3064, 3038, 3546, 3065, 3039, 3062, 3570, 3055, 3063, 3066, 3519,
     3565, 3067, 3576, 3550, 3069, 3577, 3551, 3574, 3645, 3567, 3070, 3578,
     3675, 3071, 3579, 3677, 3699, 3581, 3693, 3701, 3704, 3678]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 622,
    maskSum lsU (getMask i) = i + 248 := by decide

theorem M_ok : ∀ i ∈ Finset.range 622,
    maskSum lsU (getMask i) = i + 248 := by
  intro i hi
  have hi' : i < 622 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 248 ≤ n → n ≤ 869 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 248), ?_⟩
  have h := M_ok (n - 248) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 248 ≤ n → n + 248 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 248 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 248 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (248 : ℚ) - 1 ≤
      (67108864 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base312161720
