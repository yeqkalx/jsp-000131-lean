import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 9, 14, 16}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 9, 14, 16}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `430` entries for the `12` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·161 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3891416

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 9, 14, 16}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 161

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (9, 1), (14, 1),
   (16, 1), (3, 3), (8, 2), (3, 4), (9, 2),
   (14, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (9, 1), (14, 1),
   (16, 1), (3, 3), (8, 2), (3, 4), (9, 2),
   (14, 2), (3, 5), (16, 2), (8, 3), (3, 6),
   (9, 3), (3, 7), (14, 3), (8, 4), (16, 3),
   (3, 8), (9, 4), (3, 9), (8, 5), (14, 4),
   (3, 10), (9, 5), (16, 4), (3, 11), (8, 6),
   (3, 12), (9, 6), (14, 5), (16, 5), (3, 13),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 590 + 161 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     416, 390, 396, 382, 391, 397, 383, 404, 418, 403, 398, 419,
     421, 399, 432, 406, 412, 422, 407, 413, 423, 429, 434, 436,
     414, 435, 430, 415, 454, 431, 481, 438, 444, 466, 439, 445,
     467, 462, 483, 485, 446, 496, 470, 447, 486, 471, 477, 487,
     493, 498, 500, 478, 499, 494, 479, 867, 495, 830, 502, 508,
     831, 503, 509, 861]
  , [     871, 877, 882, 510, 862, 883, 511, 863, 1069, 879, 900, 886,
     892, 901, 887, 893, 1071, 928, 902, 908, 894, 903, 909, 895,
     916, 930, 915, 910, 931, 933, 911, 944, 918, 924, 934, 919,
     925, 935, 941, 946, 948, 926, 947, 942, 927, 966, 943, 993,
     950, 956, 978, 951, 957, 979, 974, 995, 997, 958, 1008, 982,
     959, 998, 983, 989]
  , [     999, 1005, 1010, 1012, 990, 1011, 1006, 991, 1197, 1007, 1204, 1014,
     1020, 1198, 1015, 1021, 1199, 1249, 1206, 1212, 1022, 1207, 1213, 1023,
     1230, 1251, 1253, 1214, 1264, 1238, 1215, 1254, 1239, 1245, 1255, 1261,
     1266, 1268, 1246, 1267, 1262, 1247, 1379, 1263, 1342, 1270, 1276, 1343,
     1271, 1277, 1373, 1383, 1389, 1394, 1278, 1374, 1395, 1279, 1375, 2227,
     1391, 1412, 1398, 1404]
  , [     1413, 1399, 1405, 2258, 1440, 1414, 1420, 1406, 1415, 1421, 1407, 1428,
     1442, 1427, 1422, 1443, 1445, 1423, 1456, 1430, 1436, 1446, 1431, 1437,
     1447, 1453, 1458, 1460, 1438, 1459, 1454, 1439, 1478, 1455, 1505, 1462,
     1468, 1490, 1463, 1469, 1491, 1486, 1507, 1509, 1470, 1520, 1494, 1471,
     1510, 1495, 1501, 1511, 1517, 1522, 1524, 1502, 1523, 1518, 1503, 1891,
     1519, 1854, 1526, 1532]
  , [     1855, 1527, 1533, 1885, 1895, 1901, 1906, 1534, 1886, 1907, 1535, 1887,
     2483, 1903, 1924, 1910, 1916, 1925, 1911, 1917, 2514, 1952, 1926, 1932,
     1918, 1927, 1933, 1919, 1940, 1954, 1939, 1934, 1955, 1957, 1935, 1968,
     1942, 1948, 1958, 1943, 1949, 1959, 1965, 1970, 1972, 1950, 1971, 1966,
     1951, 1990, 1967, 2017, 1974, 1980, 2002, 1975, 1981, 2003, 1998, 2019,
     2021, 1982, 2032, 2006]
  , [     1983, 2022, 2007, 2013, 2023, 2029, 2034, 2036, 2014, 2035, 2030, 2015,
     2978, 2031, 2958, 2038, 2044, 2959, 2039, 2045, 2972, 2982, 2967, 2973,
     2046, 2989, 2994, 2047, 2974, 2995, 2990, 2975, 3014, 2991, 3041, 2998,
     3004, 3026, 2999, 3005, 3027, 3022, 3043, 3045, 3006, 3056, 3030, 3007,
     3046, 3031, 3037, 3047, 3053, 3058, 3060, 3038, 3059, 3054, 3039, 3245,
     3055, 3252, 3062, 3068]
  , [     3246, 3063, 3069, 3247, 3297, 3254, 3260, 3070, 3255, 3261, 3071, 3278,
     3299, 3301, 3262, 3312, 3286, 3263, 3302, 3287, 3293, 3303, 3309, 3314,
     3316, 3294, 3315, 3310, 3295, 3427, 3311, 3390, 3318, 3324, 3391, 3319,
     3325, 3421, 3431, 3437, 3442, 3326, 3422, 3443, 3327, 3423]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 430,
    maskSum lsU (getMask i) = i + 161 := by decide

theorem M_ok : ∀ i ∈ Finset.range 430,
    maskSum lsU (getMask i) = i + 161 := by
  intro i hi
  have hi' : i < 430 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 161 ≤ n → n ≤ 590 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 161), ?_⟩
  have h := M_ok (n - 161) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 161 ≤ n → n + 161 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 161 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 161 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (161 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3891416
