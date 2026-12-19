import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 9, 13, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 9, 13, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `389` entries for the `12` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·169 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3891319

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 9, 13, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 169

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (9, 1), (13, 1),
   (19, 1), (3, 3), (8, 2), (3, 4), (9, 2),
   (13, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (9, 1), (13, 1),
   (19, 1), (3, 3), (8, 2), (3, 4), (9, 2),
   (13, 2), (3, 5), (19, 2), (8, 3), (3, 6),
   (9, 3), (3, 7), (13, 3), (8, 4), (3, 8),
   (9, 4), (19, 3), (3, 9), (13, 4), (8, 5),
   (3, 10), (9, 5), (19, 4), (3, 11), (8, 6),
   (13, 5), (3, 12), (9, 6), (3, 13), (8, 7),
   (19, 5), (3, 14), (9, 7), (13, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 557 + 169 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     383, 405, 398, 418, 420, 399, 406, 412, 432, 407, 413, 433,
     422, 428, 451, 414, 429, 436, 415, 435, 437, 430, 480, 455,
     431, 438, 444, 467, 439, 445, 482, 484, 463, 470, 446, 496,
     471, 447, 497, 486, 492, 815, 478, 493, 500, 479, 499, 501,
     494, 847, 854, 495, 502, 508, 831, 503, 509, 876, 1086, 862,
     877, 510, 863, 883]
  , [     511, 878, 900, 1133, 879, 886, 892, 1141, 887, 893, 902, 908,
     928, 903, 894, 916, 1149, 895, 917, 910, 930, 932, 911, 918,
     924, 944, 919, 925, 945, 934, 940, 963, 926, 941, 948, 927,
     947, 949, 942, 992, 967, 943, 950, 956, 979, 951, 957, 994,
     996, 975, 982, 958, 1008, 983, 959, 1009, 998, 1004, 1214, 990,
     1005, 1012, 991, 1011]
  , [     1013, 1006, 1246, 1261, 1007, 1014, 1020, 1269, 1015, 1021, 1366, 1263,
     1270, 1276, 1022, 1271, 1277, 1023, 2158, 1374, 1389, 1278, 1375, 1395,
     1279, 1390, 1412, 2182, 1391, 1398, 1404, 2174, 1399, 1405, 1414, 1420,
     1440, 1415, 1406, 1428, 2198, 1407, 1429, 1422, 1442, 1444, 1423, 1430,
     1436, 1456, 1431, 1437, 1457, 1446, 1452, 1475, 1438, 1453, 1460, 1439,
     1459, 1461, 1454, 1504]
  , [     1479, 1455, 1462, 1468, 1491, 1463, 1469, 1506, 1508, 1487, 1494, 1470,
     1520, 1495, 1471, 1521, 1510, 1516, 1839, 1502, 1517, 1524, 1503, 1523,
     1525, 1518, 1871, 1878, 1519, 1526, 1532, 1855, 1527, 1533, 1900, 2414,
     1886, 1901, 1534, 1887, 1907, 1535, 1902, 1924, 2438, 1903, 1910, 1916,
     2430, 1911, 1917, 1926, 1932, 1952, 1927, 1918, 1940, 2454, 1919, 1941,
     1934, 1954, 1956, 1935]
  , [     1942, 1948, 1968, 1943, 1949, 1969, 1958, 1964, 1987, 1950, 1965, 1972,
     1951, 1971, 1973, 1966, 2016, 1991, 1967, 1974, 1980, 2003, 1975, 1981,
     2018, 2020, 1999, 2006, 1982, 2032, 2007, 1983, 2033, 2022, 2028, 2542,
     2014, 2029, 2036, 2015, 2035, 2037, 2030, 2557, 2924, 2031, 2038, 2044,
     2558, 2039, 2045, 2559, 2926, 2948, 3181, 2046, 2934, 2940, 2047, 2935,
     2941, 2950, 2956, 2976]
  , [     2951, 2942, 2964, 3197, 2943, 2965, 2958, 2978, 2980, 2959, 2966, 2972,
     2992, 2967, 2973, 2993, 2982, 2988, 3011, 2974, 2989, 2996, 2975, 2995,
     2997, 2990, 3040, 3015, 2991, 2998, 3004, 3027, 2999, 3005, 3042, 3044,
     3023, 3030, 3006, 3056, 3031, 3007, 3057, 3046, 3052, 3262, 3038, 3053,
     3060, 3039, 3059, 3061, 3054, 3294, 3309, 3055, 3062, 3068, 3317, 3063,
     3069, 3414, 3311, 3318]
  , [     3324, 3070, 3319, 3325, 3071]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 389,
    maskSum lsU (getMask i) = i + 169 := by decide

theorem M_ok : ∀ i ∈ Finset.range 389,
    maskSum lsU (getMask i) = i + 169 := by
  intro i hi
  have hi' : i < 389 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 169 ≤ n → n ≤ 557 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 169), ?_⟩
  have h := M_ok (n - 169) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 169 ≤ n → n + 169 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 169 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 169 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (169 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3891319
