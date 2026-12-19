import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 14, 17}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 14, 17}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `431` entries for the `12` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·153 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791417

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 14, 17}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 153

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (14, 1),
   (17, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (14, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (14, 1),
   (17, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (14, 2), (3, 5), (17, 2), (7, 3), (3, 6),
   (9, 3), (3, 7), (7, 4), (14, 3), (17, 3),
   (3, 8), (9, 4), (7, 5), (3, 9), (14, 4),
   (3, 10), (9, 5), (17, 4), (7, 6), (3, 11),
   (3, 12), (9, 6), (14, 5), (7, 7), (17, 5),
   (3, 13), (3, 14), (9, 7), (7, 8), (14, 6),
   (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 583 + 153 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     367, 403, 374, 405, 380, 375, 421, 381, 432, 412, 407, 382,
     413, 423, 383, 429, 414, 436, 435, 415, 437, 465, 431, 455,
     438, 461, 444, 439, 467, 445, 469, 483, 463, 446, 470, 496,
     447, 471, 497, 477, 487, 796, 493, 478, 500, 499, 479, 501,
     798, 495, 819, 502, 821, 508, 503, 839, 509, 845, 828, 823,
     510, 829, 853, 511]
  , [     847, 830, 854, 880, 831, 855, 881, 861, 871, 1046, 877, 862,
     884, 883, 863, 885, 1091, 879, 915, 886, 917, 892, 887, 933,
     893, 944, 924, 919, 894, 925, 935, 895, 941, 926, 948, 947,
     927, 949, 977, 943, 967, 950, 973, 956, 951, 979, 957, 981,
     995, 975, 958, 982, 1008, 959, 983, 1009, 989, 999, 1149, 1005,
     990, 1012, 1011, 991]
  , [     1013, 1151, 1007, 1182, 1014, 1203, 1020, 1015, 1233, 1021, 1223, 1206,
     1229, 1022, 1207, 1235, 1023, 1237, 1251, 1231, 1214, 1238, 1264, 1215,
     1239, 1265, 1245, 1255, 1308, 1261, 1246, 1268, 1267, 1247, 1269, 1310,
     1263, 1331, 1270, 1333, 1276, 1271, 1351, 1277, 1357, 1340, 1335, 1278,
     1341, 1365, 1279, 1359, 1342, 1366, 1392, 1343, 1367, 1393, 1373, 1383,
     2236, 1389, 1374, 1396]
  , [     1395, 1375, 1397, 2238, 1391, 1427, 1398, 1429, 1404, 1399, 1445, 1405,
     1456, 1436, 1431, 1406, 1437, 1447, 1407, 1453, 1438, 1460, 1459, 1439,
     1461, 1489, 1455, 1479, 1462, 1485, 1468, 1463, 1491, 1469, 1493, 1507,
     1487, 1470, 1494, 1520, 1471, 1495, 1521, 1501, 1511, 1820, 1517, 1502,
     1524, 1523, 1503, 1525, 1822, 1519, 1843, 1526, 1845, 1532, 1527, 1863,
     1533, 1869, 1852, 1847]
  , [     1534, 1853, 1877, 1535, 1871, 1854, 1878, 1904, 1855, 1879, 1905, 1885,
     1895, 2492, 1901, 1886, 1908, 1907, 1887, 1909, 2494, 1903, 1939, 1910,
     1941, 1916, 1911, 1957, 1917, 1968, 1948, 1943, 1918, 1949, 1959, 1919,
     1965, 1950, 1972, 1971, 1951, 1973, 2001, 1967, 1991, 1974, 1997, 1980,
     1975, 2003, 1981, 2005, 2019, 1999, 1982, 2006, 2032, 1983, 2007, 2033,
     2013, 2023, 2910, 2029]
  , [     2014, 2036, 2035, 2015, 2037, 2963, 2031, 2965, 2038, 2935, 2044, 2039,
     2992, 2045, 2967, 2942, 2973, 2046, 2943, 2989, 2047, 2996, 2995, 2975,
     2997, 3025, 2991, 3015, 2998, 3021, 3004, 2999, 3027, 3005, 3029, 3043,
     3023, 3006, 3030, 3056, 3007, 3031, 3057, 3037, 3047, 3197, 3053, 3038,
     3060, 3059, 3039, 3061, 3199, 3055, 3230, 3062, 3251, 3068, 3063, 3281,
     3069, 3271, 3254, 3277]
  , [     3070, 3255, 3283, 3071, 3285, 3299, 3279, 3262, 3286, 3312, 3263, 3287,
     3313, 3293, 3303, 3356, 3309, 3294, 3316, 3315, 3295, 3317, 3358, 3311,
     3379, 3318, 3381, 3324, 3319, 3399, 3325, 3405, 3388, 3383, 3326, 3389,
     3413, 3327, 3407, 3390, 3414, 3440, 3391, 3415, 3441, 3421, 3431]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 431,
    maskSum lsU (getMask i) = i + 153 := by decide

theorem M_ok : ∀ i ∈ Finset.range 431,
    maskSum lsU (getMask i) = i + 153 := by
  intro i hi
  have hi' : i < 431 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 153 ≤ n → n ≤ 583 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 153), ?_⟩
  have h := M_ok (n - 153) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 153 ≤ n → n + 153 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 153 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 153 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (153 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3791417
