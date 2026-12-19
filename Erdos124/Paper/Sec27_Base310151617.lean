import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 10, 15, 16, 17}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 10, 15, 16, 17}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `593` entries for the `12` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·205 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base310151617

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 10, 15, 16, 17}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 205

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (10, 1), (15, 1), (16, 1),
   (17, 1), (3, 3), (3, 4), (10, 2), (15, 2),
   (3, 5), (16, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (10, 1), (15, 1), (16, 1),
   (17, 1), (3, 3), (3, 4), (10, 2), (15, 2),
   (3, 5), (16, 2), (17, 2), (3, 6), (10, 3),
   (3, 7), (15, 3), (16, 3), (17, 3), (3, 8),
   (10, 4), (3, 9), (15, 4), (3, 10), (16, 4),
   (17, 4), (10, 5), (3, 11), (3, 12), (15, 5),
   (10, 6), (16, 5), (17, 5), (3, 13), (3, 14),
   (10, 7), (15, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 797 + 205 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     394, 396, 404, 395, 397, 405, 421, 408, 424, 432, 398, 406,
     422, 399, 407, 423, 410, 412, 428, 411, 413, 429, 437, 481,
     440, 455, 414, 430, 438, 415, 431, 439, 469, 442, 444, 488,
     443, 445, 470, 486, 463, 471, 487, 446, 476, 492, 447, 477,
     493, 501, 549, 504, 552, 478, 494, 502, 479, 495, 503, 551,
     506, 508, 556, 507]
  , [     509, 557, 565, 609, 568, 583, 510, 558, 566, 511, 559, 567,
     597, 570, 572, 616, 571, 573, 598, 614, 591, 599, 615, 574,
     604, 620, 575, 605, 621, 629, 1109, 632, 1084, 606, 622, 630,
     607, 623, 631, 1111, 634, 636, 1116, 635, 637, 1117, 642, 644,
     2109, 643, 638, 1118, 648, 639, 672, 649, 646, 673, 1146, 647,
     2165, 650, 652, 660]
  , [     651, 653, 661, 677, 664, 680, 688, 654, 662, 678, 655, 663,
     679, 666, 668, 684, 667, 669, 685, 693, 737, 696, 711, 670,
     686, 694, 671, 687, 695, 725, 698, 700, 744, 699, 701, 726,
     742, 719, 727, 743, 702, 732, 748, 703, 733, 749, 757, 823,
     760, 826, 734, 750, 758, 735, 751, 759, 847, 762, 764, 830,
     763, 765, 831, 861]
  , [     877, 885, 1272, 766, 1246, 862, 767, 886, 863, 879, 887, 1274,
     890, 892, 1275, 891, 893, 1373, 898, 900, 2271, 899, 894, 1374,
     904, 895, 928, 905, 902, 929, 1402, 903, 2421, 906, 908, 916,
     907, 909, 917, 933, 920, 936, 944, 910, 918, 934, 911, 919,
     935, 922, 924, 940, 923, 925, 941, 949, 993, 952, 967, 926,
     942, 950, 927, 943]
  , [     951, 981, 954, 956, 1000, 955, 957, 982, 998, 975, 983, 999,
     958, 988, 1004, 959, 989, 1005, 1013, 1493, 1016, 1468, 990, 1006,
     1014, 991, 1007, 1015, 1495, 1018, 1020, 1500, 1019, 1021, 1501, 1517,
     1525, 1573, 1528, 1022, 1502, 1518, 1023, 1503, 1519, 1527, 1575, 1530,
     1532, 1580, 1531, 1533, 1581, 1589, 1633, 1592, 1607, 1534, 1582, 1590,
     1535, 1583, 1591, 1621]
  , [     1594, 1596, 1640, 1595, 1597, 1622, 1638, 1615, 1623, 1639, 1598, 1628,
     1644, 1599, 1629, 1645, 1653, 2621, 1656, 2662, 1630, 1646, 1654, 1631,
     1647, 1655, 2623, 1658, 1660, 2677, 1659, 1661, 3132, 1666, 1668, 2678,
     1667, 1662, 2679, 1672, 1663, 1696, 1673, 1670, 1697, 3165, 1671, 2692,
     1674, 1676, 1684, 1675, 1677, 1685, 1701, 1688, 1704, 1712, 1678, 1686,
     1702, 1679, 1687, 1703]
  , [     1690, 1692, 1708, 1691, 1693, 1709, 1717, 1761, 1720, 1735, 1694, 1710,
     1718, 1695, 1711, 1719, 1749, 1722, 1724, 1768, 1723, 1725, 1750, 1766,
     1743, 1751, 1767, 1726, 1756, 1772, 1727, 1757, 1773, 1781, 1847, 1784,
     1850, 1758, 1774, 1782, 1759, 1775, 1783, 1871, 1786, 1788, 1854, 1787,
     1789, 1855, 1885, 1901, 1909, 2783, 1790, 2807, 1886, 1791, 1910, 1887,
     1903, 1911, 2879, 1914]
  , [     1916, 2933, 1915, 1917, 3294, 1922, 1924, 2934, 1923, 1918, 2935, 1928,
     1919, 1952, 1929, 1926, 1953, 3421, 1927, 2948, 1930, 1932, 1940, 1931,
     1933, 1941, 1957, 1944, 1960, 1968, 1934, 1942, 1958, 1935, 1943, 1959,
     1946, 1948, 1964, 1947, 1949, 1965, 1973, 2017, 1976, 1991, 1950, 1966,
     1974, 1951, 1967, 1975, 2005, 1978, 1980, 2024, 1979, 1981, 2006, 2022,
     1999, 2007, 2023, 1982]
  , [     2012, 2028, 1983, 2013, 2029, 2037, 3005, 2040, 3046, 2014, 2030, 2038,
     2015, 2031, 2039, 3007, 2042, 2044, 3061, 2043, 2045, 3516, 3038, 3054,
     3062, 3039, 2046, 3063, 3543, 2047, 3068, 3548, 3067, 3069, 3549, 3565,
     3573, 3621, 3576, 3070, 3550, 3566, 3071, 3551, 3567, 3575, 3623, 3578,
     3580, 3628, 3579, 3581, 3629, 3637, 3681, 3640, 3655, 3582, 3630, 3638,
     3583, 3631, 3639, 3669]
  , [     3642, 3644, 3688, 3643, 3645, 3670, 3686, 3663, 3671, 3687, 3646, 3676,
     3692, 3647, 3677, 3693, 3701]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 593,
    maskSum lsU (getMask i) = i + 205 := by decide

theorem M_ok : ∀ i ∈ Finset.range 593,
    maskSum lsU (getMask i) = i + 205 := by
  intro i hi
  have hi' : i < 593 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 205 ≤ n → n ≤ 797 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 205), ?_⟩
  have h := M_ok (n - 205) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 205 ≤ n → n + 205 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 205 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 205 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (205 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base310151617
