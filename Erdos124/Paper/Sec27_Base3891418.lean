import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 9, 14, 18}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 9, 14, 18}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `396` entries for the `12` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·179 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3891418

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 9, 14, 18}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 179

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (9, 1), (14, 1),
   (18, 1), (3, 3), (8, 2), (3, 4), (9, 2),
   (14, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (9, 1), (14, 1),
   (18, 1), (3, 3), (8, 2), (3, 4), (9, 2),
   (14, 2), (3, 5), (18, 2), (8, 3), (3, 6),
   (9, 3), (3, 7), (14, 3), (8, 4), (18, 3),
   (3, 8), (9, 4), (3, 9), (8, 5), (14, 4),
   (3, 10), (9, 5), (18, 4), (3, 11), (8, 6),
   (3, 12), (9, 6), (14, 5), (3, 13), (18, 5),
   (8, 7), (3, 14), (9, 7), (14, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 574 + 179 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     407, 413, 428, 775, 423, 429, 414, 436, 787, 415, 430, 460,
     783, 431, 461, 438, 444, 791, 439, 445, 484, 807, 463, 485,
     446, 476, 799, 447, 477, 492, 815, 487, 493, 478, 500, 823,
     479, 494, 1037, 847, 495, 830, 502, 508, 831, 503, 509, 896,
     871, 877, 862, 510, 1053, 863, 511, 898, 900, 879, 899, 886,
     892, 912, 887, 893]
  , [     902, 908, 1078, 903, 894, 914, 916, 895, 915, 910, 932, 1086,
     911, 933, 918, 924, 1132, 919, 925, 940, 1118, 935, 941, 926,
     948, 1154, 927, 942, 972, 1142, 943, 973, 950, 956, 1158, 951,
     957, 996, 1150, 975, 997, 958, 988, 1166, 959, 989, 1004, 1189,
     999, 1005, 990, 1012, 1181, 991, 1006, 1191, 1197, 1007, 1204, 1014,
     1020, 1198, 1015, 1021]
  , [     1199, 1229, 1206, 1212, 1022, 1207, 1213, 1023, 1319, 1231, 1253, 1214,
     1244, 1311, 1215, 1245, 1260, 1327, 1255, 1261, 1246, 1268, 1335, 1247,
     1262, 2195, 1359, 1263, 1342, 1270, 1276, 1343, 1271, 1277, 1408, 1383,
     1389, 1374, 1278, 2221, 1375, 1279, 1410, 1412, 1391, 1411, 1398, 1404,
     1424, 1399, 1405, 1414, 1420, 2237, 1415, 1406, 1426, 1428, 1407, 1427,
     1422, 1444, 1795, 1423]
  , [     1445, 1430, 1436, 2270, 1431, 1437, 1452, 1799, 1447, 1453, 1438, 1460,
     1811, 1439, 1454, 1484, 1807, 1455, 1485, 1462, 1468, 1815, 1463, 1469,
     1508, 1831, 1487, 1509, 1470, 1500, 1823, 1471, 1501, 1516, 1839, 1511,
     1517, 1502, 1524, 1847, 1503, 1518, 2451, 1871, 1519, 1854, 1526, 1532,
     1855, 1527, 1533, 1920, 1895, 1901, 1886, 1534, 2477, 1887, 1535, 1922,
     1924, 1903, 1923, 1910]
  , [     1916, 1936, 1911, 1917, 1926, 1932, 2493, 1927, 1918, 1938, 1940, 1919,
     1939, 1934, 1956, 2525, 1935, 1957, 1942, 1948, 2526, 1943, 1949, 1964,
     2542, 1959, 1965, 1950, 1972, 2550, 1951, 1966, 1996, 2557, 1967, 1997,
     1974, 1980, 2558, 1975, 1981, 2020, 2946, 1999, 2021, 1982, 2012, 2940,
     1983, 2013, 2028, 2950, 2023, 2029, 2014, 2036, 2962, 2015, 2030, 2963,
     2958, 2031, 3134, 2038]
  , [     2044, 2966, 2039, 2045, 2967, 2973, 2988, 3166, 2046, 2989, 2974, 2047,
     3202, 2975, 2990, 3020, 3190, 2991, 3021, 2998, 3004, 3206, 2999, 3005,
     3044, 3198, 3023, 3045, 3006, 3036, 3214, 3007, 3037, 3052, 3237, 3047,
     3053, 3038, 3060, 3229, 3039, 3054, 3239, 3245, 3055, 3252, 3062, 3068,
     3246, 3063, 3069, 3247, 3277, 3254, 3260, 3070, 3255, 3261, 3071, 3367,
     3279, 3301, 3262, 3292]
  , [     3359, 3263, 3293, 3308, 3375, 3303, 3309, 3294, 3316, 3383, 3295, 3310]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 396,
    maskSum lsU (getMask i) = i + 179 := by decide

theorem M_ok : ∀ i ∈ Finset.range 396,
    maskSum lsU (getMask i) = i + 179 := by
  intro i hi
  have hi' : i < 396 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 179 ≤ n → n ≤ 574 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 179), ?_⟩
  have h := M_ok (n - 179) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 179 ≤ n → n + 179 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 179 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 179 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (179 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3891418
