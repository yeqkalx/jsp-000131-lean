import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 10, 12, 18, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 10, 12, 18, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `557` entries for the `12` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·217 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base310121819

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 10, 12, 18, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 217

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (10, 1), (12, 1), (18, 1),
   (19, 1), (3, 3), (3, 4), (10, 2), (12, 2),
   (3, 5), (18, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (10, 1), (12, 1), (18, 1),
   (19, 1), (3, 3), (3, 4), (10, 2), (12, 2),
   (3, 5), (18, 2), (19, 2), (3, 6), (10, 3),
   (12, 3), (3, 7), (18, 3), (3, 8), (19, 3),
   (10, 4), (3, 9), (12, 4), (3, 10), (10, 5),
   (18, 4), (19, 4), (3, 11), (12, 5), (3, 12),
   (10, 6), (3, 13), (18, 5), (19, 5), (12, 6),
   (3, 14), (10, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 773 + 217 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     450, 406, 422, 410, 407, 423, 411, 413, 429, 464, 434, 436,
     458, 414, 430, 459, 415, 431, 466, 468, 438, 467, 442, 439,
     473, 443, 445, 646, 470, 486, 474, 471, 446, 475, 477, 447,
     660, 498, 500, 654, 478, 494, 655, 479, 495, 662, 678, 502,
     663, 506, 503, 669, 507, 509, 690, 692, 714, 670, 686, 510,
     671, 687, 511, 724]
  , [     694, 723, 698, 695, 729, 699, 701, 813, 726, 742, 730, 727,
     702, 731, 733, 703, 815, 754, 756, 822, 734, 750, 823, 735,
     751, 829, 1110, 758, 870, 762, 759, 830, 763, 765, 831, 1138,
     882, 884, 1118, 766, 878, 1119, 767, 879, 896, 1142, 886, 897,
     890, 887, 1147, 891, 893, 898, 900, 1155, 899, 901, 894, 905,
     1151, 895, 912, 902]
  , [     1162, 906, 903, 1163, 907, 909, 1170, 914, 916, 932, 915, 910,
     933, 921, 911, 1218, 962, 918, 934, 922, 919, 935, 923, 925,
     941, 976, 946, 948, 970, 926, 942, 971, 927, 943, 978, 980,
     950, 979, 954, 951, 985, 955, 957, 1238, 982, 998, 986, 983,
     958, 987, 989, 959, 1266, 1010, 1012, 1246, 990, 1006, 1247, 991,
     1007, 1542, 1270, 1014]
  , [     1274, 1018, 1015, 1275, 1019, 1021, 1556, 1394, 1396, 1550, 1278, 1022,
     1551, 1279, 1023, 1408, 1574, 1398, 1409, 1402, 1399, 1565, 1403, 1405,
     1410, 1412, 1610, 1411, 1413, 1406, 1417, 1583, 1407, 1424, 1414, 1619,
     1418, 1415, 1625, 1419, 1421, 2256, 1426, 1428, 1444, 1427, 1422, 1445,
     1433, 1423, 2258, 1474, 1430, 1446, 1434, 1431, 1447, 1435, 1437, 1453,
     1488, 1458, 1460, 1482]
  , [     1438, 1454, 1483, 1439, 1455, 1490, 1492, 1462, 1491, 1466, 1463, 1497,
     1467, 1469, 1670, 1494, 1510, 1498, 1495, 1470, 1499, 1501, 1471, 1684,
     1522, 1524, 1678, 1502, 1518, 1679, 1503, 1519, 1686, 1702, 1526, 1687,
     1530, 1527, 1693, 1531, 1533, 1714, 1716, 1738, 1694, 1710, 1534, 1695,
     1711, 1535, 1748, 1718, 1747, 1722, 1719, 1753, 1723, 1725, 1837, 1750,
     1766, 1754, 1751, 1726]
  , [     1755, 1757, 1727, 1839, 1778, 1780, 1846, 1758, 1774, 1847, 1759, 1775,
     1853, 2512, 1782, 1894, 1786, 1783, 1854, 1787, 1789, 1855, 2514, 1906,
     1908, 2515, 1790, 1902, 2521, 1791, 1903, 1920, 2518, 1910, 1921, 1914,
     1911, 2523, 1915, 1917, 1922, 1924, 2548, 1923, 1925, 1918, 1929, 2527,
     1919, 1936, 1926, 2550, 1930, 1927, 2551, 1931, 1933, 2557, 1938, 1940,
     1956, 1939, 1934, 1957]
  , [     1945, 1935, 2559, 1986, 1942, 1958, 1946, 1943, 1959, 1947, 1949, 1965,
     2000, 1970, 1972, 1994, 1950, 1966, 1995, 1951, 1967, 2002, 2004, 1974,
     2003, 1978, 1975, 2009, 1979, 1981, 3158, 2006, 2022, 2010, 2007, 1982,
     2011, 2013, 1983, 3186, 2034, 2036, 3166, 2014, 2030, 3167, 2015, 2031,
     2944, 3190, 2038, 2945, 2042, 2039, 3195, 2043, 2045, 2946, 2948, 3203,
     2947, 2949, 2046, 2953]
  , [     3199, 2047, 2960, 2950, 3210, 2954, 2951, 3211, 2955, 2957, 3218, 2962,
     2964, 2980, 2963, 2958, 2981, 2969, 2959, 3266, 3010, 2966, 2982, 2970,
     2967, 2983, 2971, 2973, 2989, 3024, 2994, 2996, 3018, 2974, 2990, 3019,
     2975, 2991, 3026, 3028, 2998, 3027, 3002, 2999, 3033, 3003, 3005, 3286,
     3030, 3046, 3034, 3031, 3006, 3035, 3037, 3007, 3314, 3058, 3060, 3294,
     3038, 3054, 3295, 3039]
  , [     3055, 3590, 3318, 3062, 3322, 3066, 3063, 3323, 3067, 3069, 3604, 3442,
     3444, 3598, 3326, 3070, 3599, 3327, 3071, 3456, 3622, 3446, 3457, 3450,
     3447, 3613, 3451, 3453, 3458, 3460, 3658, 3459, 3461, 3454, 3465, 3631,
     3455, 3472, 3462, 3667, 3466, 3463, 3673, 3467, 3469]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 557,
    maskSum lsU (getMask i) = i + 217 := by decide

theorem M_ok : ∀ i ∈ Finset.range 557,
    maskSum lsU (getMask i) = i + 217 := by
  intro i hi
  have hi' : i < 557 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 217 ≤ n → n ≤ 773 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 217), ?_⟩
  have h := M_ok (n - 217) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 217 ≤ n → n + 217 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 217 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 217 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (217 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base310121819
