import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 6, 12}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 6, 12}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `660` entries for the `12` smallest labels of the row; the remaining
`24` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·125 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base45612

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 6, 12}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 125

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (6, 1), (12, 1), (4, 2),
   (5, 2), (6, 2), (4, 3), (5, 3), (12, 2),
   (6, 3), (4, 4)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (6, 1), (12, 1), (4, 2),
   (5, 2), (6, 2), (4, 3), (5, 3), (12, 2),
   (6, 3), (4, 4), (5, 4), (4, 5), (6, 4),
   (12, 3), (5, 5), (4, 6), (6, 5), (5, 6),
   (4, 7), (12, 4), (6, 6), (4, 8), (5, 7),
   (12, 5), (4, 9), (6, 7), (5, 8), (4, 10),
   (6, 8), (5, 9), (12, 6), (4, 11), (5, 10),
   (6, 9)]

theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide

theorem D₀_nonempty : D₀.Nonempty := by decide

theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ 12 := by decide

theorem bound_Y : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < Y → p.2 < 12 := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ 12 ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)
  have := pow_ge p.1 h1
  unfold labelWeight at h3
  omega

theorem labelsBelow_Y : labelsBelow D₀ 1 Y =
    (D₀ ×ˢ Finset.range 12).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < Y) :=
  labelsBelow_eq_of_range bound_Y (by decide)

theorem labelsBelow_eq : labelsBelow D₀ 1 Y = lsAll.toFinset := by
  rw [labelsBelow_Y]; decide

theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ 1 Y := by
  rw [labelsBelow_eq]; decide

theorem lsU_nodup : lsU.Nodup := by decide

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 784 + 125 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     211, 187, 189, 190, 225, 226, 215, 191, 218, 220, 229, 230,
     219, 221, 222, 231, 233, 234, 223, 512, 241, 235, 237, 238,
     514, 243, 245, 239, 248, 289, 290, 247, 249, 250, 252, 293,
     294, 251, 253, 254, 295, 297, 298, 255, 531, 305, 299, 301,
     302, 546, 307, 309, 303, 312, 332, 550, 311, 313, 314, 316,
     553, 339, 315, 317]
  , [     318, 353, 354, 343, 319, 346, 348, 357, 358, 347, 349, 350,
     359, 361, 362, 351, 393, 369, 363, 365, 366, 395, 371, 373,
     367, 376, 405, 399, 375, 377, 378, 380, 409, 410, 379, 381,
     382, 411, 413, 414, 383, 425, 426, 415, 632, 433, 427, 429,
     430, 634, 435, 437, 431, 440, 460, 638, 439, 441, 442, 444,
     681, 467, 443, 445]
  , [     446, 481, 482, 471, 447, 474, 476, 485, 486, 475, 477, 478,
     487, 489, 490, 479, 723, 497, 491, 493, 494, 738, 499, 501,
     495, 504, 741, 742, 503, 505, 506, 508, 745, 746, 507, 509,
     510, 747, 749, 750, 511, 755, 757, 751, 760, 801, 802, 759,
     761, 762, 764, 805, 806, 763, 765, 766, 807, 809, 810, 767,
     1178, 817, 811, 813]
  , [     814, 1181, 819, 821, 815, 824, 844, 2111, 823, 825, 826, 828,
     2139, 851, 827, 829, 830, 865, 866, 855, 831, 858, 860, 869,
     870, 859, 861, 862, 871, 873, 874, 863, 905, 881, 875, 877,
     878, 907, 883, 885, 879, 888, 917, 911, 887, 889, 890, 892,
     921, 922, 891, 893, 894, 923, 925, 926, 895, 937, 938, 927,
     1318, 945, 939, 941]
  , [     942, 1321, 947, 949, 943, 952, 972, 1325, 951, 953, 954, 956,
     1327, 979, 955, 957, 958, 993, 994, 983, 959, 986, 988, 997,
     998, 987, 989, 990, 999, 1001, 1002, 991, 1382, 1009, 1003, 1005,
     1006, 1385, 1011, 1013, 1007, 1016, 1387, 1389, 1015, 1017, 1018, 1020,
     1391, 1400, 1019, 1021, 1022, 1401, 1402, 1404, 1023, 1434, 1403, 1405,
     1406, 1435, 1437, 1438]
  , [     1407, 1449, 1450, 1439, 1656, 1457, 1451, 1453, 1454, 1658, 1459, 1461,
     1455, 1464, 1484, 1662, 1463, 1465, 1466, 1468, 1705, 1491, 1467, 1469,
     1470, 1505, 1506, 1495, 1471, 1498, 1500, 1509, 1510, 1499, 1501, 1502,
     1511, 1513, 1514, 1503, 1747, 1521, 1515, 1517, 1518, 1762, 1523, 1525,
     1519, 1528, 1765, 1766, 1527, 1529, 1530, 1532, 1769, 1770, 1531, 1533,
     1534, 1771, 1773, 1774]
  , [     1535, 1779, 1781, 1775, 1784, 1825, 1826, 1783, 1785, 1786, 1788, 1829,
     1830, 1787, 1789, 1790, 1831, 1833, 1834, 1791, 2542, 1841, 1835, 1837,
     1838, 2552, 1843, 1845, 1839, 1848, 1868, 2556, 1847, 1849, 1850, 1852,
     2558, 1875, 1851, 1853, 1854, 1889, 1890, 1879, 1855, 1882, 1884, 1893,
     1894, 1883, 1885, 1886, 1895, 1897, 1898, 1887, 1929, 1905, 1899, 1901,
     1902, 1931, 1907, 1909]
  , [     1903, 1912, 1941, 1935, 1911, 1913, 1914, 1916, 1945, 1946, 1915, 1917,
     1918, 1947, 1949, 1950, 1919, 1961, 1962, 1951, 2879, 1969, 1963, 1965,
     1966, 2907, 1971, 1973, 1967, 1976, 1996, 2911, 1975, 1977, 1978, 1980,
     2926, 2003, 1979, 1981, 1982, 2017, 2018, 2007, 1983, 2010, 2012, 2021,
     2022, 2011, 2013, 2014, 2023, 2025, 2026, 2015, 2943, 2033, 2027, 2029,
     2030, 2993, 2035, 2037]
  , [     2031, 2040, 2995, 2997, 2039, 2041, 2042, 2044, 2999, 3001, 2043, 2045,
     2046, 3027, 3003, 3005, 2047, 3041, 3042, 3031, 3007, 3034, 3036, 3045,
     3046, 3035, 3037, 3038, 3047, 3049, 3050, 3039, 3430, 3057, 3051, 3053,
     3054, 3433, 3059, 3061, 3055, 3064, 3435, 3437, 3063, 3065, 3066, 3068,
     3439, 3448, 3067, 3069, 3070, 3449, 3450, 3452, 3071, 3482, 3451, 3453,
     3454, 3483, 3485, 3486]
  , [     3455, 3497, 3498, 3487, 3704, 3505, 3499, 3501, 3502, 3706, 3507, 3509,
     3503, 3512, 3532, 3710, 3511, 3513, 3514, 3516, 3753, 3539, 3515, 3517,
     3518, 3553, 3554, 3543, 3519, 3546, 3548, 3557, 3558, 3547, 3549, 3550,
     3559, 3561, 3562, 3551, 3795, 3569, 3563, 3565, 3566, 3810, 3571, 3573,
     3567, 3576, 3813, 3814, 3575, 3577, 3578, 3580, 3817, 3818, 3579, 3581,
     3582, 3819, 3821, 3822]
  , [     3583, 3827, 3829, 3823, 3832, 3873, 3874, 3831, 3833, 3834, 3836, 3877,
     3878, 3835, 3837, 3838, 3879, 3881, 3882, 3839]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 660,
    maskSum lsU (getMask i) = i + 125 := by decide

theorem M_ok : ∀ i ∈ Finset.range 660,
    maskSum lsU (getMask i) = i + 125 := by
  intro i hi
  have hi' : i < 660 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 125 ≤ n → n ≤ 784 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 125), ?_⟩
  have h := M_ok (n - 125) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 125 ≤ n → n + 125 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 125 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 125 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (125 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base45612
