import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 10, 14, 19, 20}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 10, 14, 19, 20}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `688` entries for the `12` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·198 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base310141920

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 10, 14, 19, 20}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 198

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (10, 1), (14, 1), (19, 1),
   (20, 1), (3, 3), (3, 4), (10, 2), (14, 2),
   (3, 5), (19, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (10, 1), (14, 1), (19, 1),
   (20, 1), (3, 3), (3, 4), (10, 2), (14, 2),
   (3, 5), (19, 2), (20, 2), (3, 6), (10, 3),
   (3, 7), (14, 3), (3, 8), (19, 3), (20, 3),
   (10, 4), (3, 9), (14, 4), (3, 10), (10, 5),
   (19, 4), (20, 4), (3, 11), (3, 12), (14, 5),
   (10, 6), (3, 13), (19, 5), (20, 5), (3, 14),
   (14, 6), (10, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 885 + 198 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     393, 382, 390, 416, 383, 391, 394, 396, 516, 395, 397, 402,
     404, 420, 403, 405, 398, 424, 544, 399, 425, 406, 422, 453,
     407, 410, 412, 428, 411, 413, 429, 434, 436, 458, 435, 414,
     430, 461, 415, 431, 484, 438, 469, 462, 439, 442, 444, 489,
     443, 445, 542, 471, 474, 476, 492, 446, 477, 493, 447, 500,
     570, 499, 478, 494]
  , [     573, 479, 495, 602, 502, 620, 574, 503, 506, 508, 628, 507,
     509, 606, 622, 640, 607, 623, 510, 630, 1062, 511, 631, 634,
     636, 644, 635, 637, 645, 648, 1076, 1098, 649, 638, 646, 672,
     639, 647, 650, 652, 1109, 651, 653, 658, 660, 676, 659, 661,
     654, 680, 1114, 655, 681, 662, 678, 709, 663, 666, 668, 684,
     667, 669, 685, 690]
  , [     692, 714, 691, 670, 686, 717, 671, 687, 740, 694, 725, 718,
     695, 698, 700, 745, 699, 701, 818, 727, 730, 732, 748, 702,
     733, 749, 703, 756, 822, 755, 734, 750, 826, 735, 751, 827,
     758, 1190, 855, 759, 762, 764, 830, 763, 765, 831, 884, 1204,
     883, 862, 766, 896, 863, 767, 897, 886, 1206, 1237, 887, 890,
     892, 900, 891, 893]
  , [     901, 904, 1239, 1242, 905, 894, 902, 928, 895, 903, 906, 908,
     1267, 907, 909, 914, 916, 932, 915, 917, 910, 936, 1271, 911,
     937, 918, 934, 965, 919, 922, 924, 940, 923, 925, 941, 946,
     948, 970, 947, 926, 942, 973, 927, 943, 996, 950, 981, 974,
     951, 954, 956, 1001, 955, 957, 1440, 983, 986, 988, 1004, 958,
     989, 1005, 959, 1012]
  , [     1444, 1011, 990, 1006, 1448, 991, 1007, 1449, 1014, 1446, 1477, 1015,
     1018, 1020, 1452, 1019, 1021, 1453, 1458, 1460, 1482, 1459, 1022, 1454,
     1485, 1023, 1455, 1508, 1462, 1493, 1486, 1463, 1466, 1468, 1513, 1467,
     1469, 1566, 1495, 1498, 1500, 1516, 1470, 1501, 1517, 1471, 1524, 1594,
     1523, 1502, 1518, 1597, 1503, 1519, 1626, 1526, 1644, 1598, 1527, 1530,
     1532, 1652, 1531, 1533]
  , [     1630, 1646, 1664, 1631, 1647, 1534, 1654, 2287, 1535, 1655, 1658, 1660,
     1668, 1659, 1661, 1669, 1672, 2301, 2367, 1673, 1662, 1670, 1696, 1663,
     1671, 1674, 1676, 2433, 1675, 1677, 1682, 1684, 1700, 1683, 1685, 1678,
     1704, 2437, 1679, 1705, 1686, 1702, 1733, 1687, 1690, 1692, 1708, 1691,
     1693, 1709, 1714, 1716, 1738, 1715, 1694, 1710, 1741, 1695, 1711, 1764,
     1718, 1749, 1742, 1719]
  , [     1722, 1724, 1769, 1723, 1725, 1842, 1751, 1754, 1756, 1772, 1726, 1757,
     1773, 1727, 1780, 1846, 1779, 1758, 1774, 1850, 1759, 1775, 1851, 1782,
     2537, 1879, 1783, 1786, 1788, 1854, 1787, 1789, 1855, 1908, 2541, 1907,
     1886, 1790, 1920, 1887, 1791, 1921, 1910, 2543, 2650, 1911, 1914, 1916,
     1924, 1915, 1917, 1925, 1928, 2557, 2654, 1929, 1918, 1926, 1952, 1919,
     1927, 1930, 1932, 2679]
  , [     1931, 1933, 1938, 1940, 1956, 1939, 1941, 1934, 1960, 2697, 1935, 1961,
     1942, 1958, 1989, 1943, 1946, 1948, 1964, 1947, 1949, 1965, 1970, 1972,
     1994, 1971, 1950, 1966, 1997, 1951, 1967, 2020, 1974, 2005, 1998, 1975,
     1978, 1980, 2025, 1979, 1981, 2740, 2007, 2010, 2012, 2028, 1982, 2013,
     2029, 1983, 2036, 2773, 2035, 2014, 2030, 2748, 2015, 2031, 2749, 2038,
     2775, 2778, 2039, 2042]
  , [     2044, 2781, 2043, 2045, 2804, 2870, 2803, 2782, 2798, 2046, 2783, 2799,
     2047, 2806, 3238, 2903, 2807, 2810, 2812, 2878, 2811, 2813, 2879, 2932,
     3252, 2931, 2910, 2814, 2944, 2911, 2815, 2945, 2934, 3254, 3285, 2935,
     2938, 2940, 2948, 2939, 2941, 2949, 2952, 3287, 3290, 2953, 2942, 2950,
     2976, 2943, 2951, 2954, 2956, 3315, 2955, 2957, 2962, 2964, 2980, 2963,
     2965, 2958, 2984, 3319]
  , [     2959, 2985, 2966, 2982, 3013, 2967, 2970, 2972, 2988, 2971, 2973, 2989,
     2994, 2996, 3018, 2995, 2974, 2990, 3021, 2975, 2991, 3044, 2998, 3029,
     3022, 2999, 3002, 3004, 3049, 3003, 3005, 3488, 3031, 3034, 3036, 3052,
     3006, 3037, 3053, 3007, 3060, 3492, 3059, 3038, 3054, 3496, 3039, 3055,
     3497, 3062, 3494, 3525, 3063, 3066, 3068, 3500, 3067, 3069, 3501, 3506,
     3508, 3530, 3507, 3070]
  , [     3502, 3533, 3071, 3503, 3556, 3510, 3541, 3534, 3511, 3514, 3516, 3561,
     3515, 3517, 3614, 3543, 3546, 3548, 3564, 3518, 3549, 3565, 3519, 3572,
     3642, 3571, 3550, 3566, 3645, 3551, 3567, 3674, 3574, 3692, 3646, 3575,
     3578, 3580, 3700, 3579, 3581, 3678, 3694, 3712, 3679, 3695, 3582, 3702]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 688,
    maskSum lsU (getMask i) = i + 198 := by decide

theorem M_ok : ∀ i ∈ Finset.range 688,
    maskSum lsU (getMask i) = i + 198 := by
  intro i hi
  have hi' : i < 688 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 198 ≤ n → n ≤ 885 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 198), ?_⟩
  have h := M_ok (n - 198) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 198 ≤ n → n + 198 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 198 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 198 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (198 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base310141920
