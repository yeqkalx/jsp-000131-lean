import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 9, 14, 15}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 9, 14, 15}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `403` entries for the `12` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·165 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3891415

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 9, 14, 15}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 165

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (9, 1), (14, 1),
   (15, 1), (3, 3), (8, 2), (3, 4), (9, 2),
   (14, 2), (15, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (9, 1), (14, 1),
   (15, 1), (3, 3), (8, 2), (3, 4), (9, 2),
   (14, 2), (15, 2), (3, 5), (8, 3), (3, 6),
   (9, 3), (3, 7), (14, 3), (15, 3), (8, 4),
   (3, 8), (9, 4), (3, 9), (8, 5), (14, 4),
   (15, 4), (3, 10), (9, 5), (3, 11), (8, 6),
   (3, 12), (9, 6), (14, 5), (15, 5), (3, 13),
   (8, 7), (3, 14), (9, 7), (14, 6), (15, 6),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 567 + 165 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     391, 383, 402, 404, 420, 403, 398, 421, 771, 399, 449, 406,
     412, 428, 407, 413, 429, 434, 436, 453, 414, 430, 480, 415,
     431, 460, 438, 444, 461, 439, 445, 484, 467, 462, 485, 446,
     463, 798, 447, 476, 492, 471, 477, 493, 498, 500, 823, 478,
     494, 851, 479, 495, 830, 502, 508, 831, 503, 509, 855, 861,
     877, 882, 510, 1052]
  , [     862, 511, 1053, 863, 879, 898, 886, 892, 899, 887, 893, 912,
     928, 1078, 902, 894, 1079, 903, 895, 914, 916, 932, 915, 910,
     933, 1087, 911, 961, 918, 924, 940, 919, 925, 941, 946, 948,
     965, 926, 942, 992, 927, 943, 972, 950, 956, 973, 951, 957,
     996, 979, 974, 997, 958, 975, 1172, 959, 988, 1004, 983, 989,
     1005, 1010, 1012, 1180]
  , [     990, 1006, 1181, 991, 1007, 1204, 1014, 1020, 1198, 1015, 1021, 1199,
     1228, 1206, 1212, 1022, 1207, 1213, 1023, 1235, 1230, 1253, 1214, 1231,
     1310, 1215, 1244, 1260, 1239, 1245, 1261, 1266, 1268, 1335, 1246, 1262,
     1363, 1247, 1263, 1342, 1270, 1276, 1343, 1271, 1277, 1367, 1373, 1389,
     1394, 1278, 2277, 1374, 1279, 2334, 1375, 1391, 1410, 1398, 1404, 1411,
     1399, 1405, 1424, 1440]
  , [     2286, 1414, 1406, 2287, 1415, 1407, 1426, 1428, 1444, 1427, 1422, 1445,
     1795, 1423, 1473, 1430, 1436, 1452, 1431, 1437, 1453, 1458, 1460, 1477,
     1438, 1454, 1504, 1439, 1455, 1484, 1462, 1468, 1485, 1463, 1469, 1508,
     1491, 1486, 1509, 1470, 1487, 1822, 1471, 1500, 1516, 1495, 1501, 1517,
     1522, 1524, 1847, 1502, 1518, 1875, 1503, 1519, 1854, 1526, 1532, 1855,
     1527, 1533, 1879, 1885]
  , [     1901, 1906, 1534, 2533, 1886, 1535, 2846, 1887, 1903, 1922, 1910, 1916,
     1923, 1911, 1917, 1936, 1952, 2542, 1926, 1918, 2543, 1927, 1919, 1938,
     1940, 1956, 1939, 1934, 1957, 2925, 1935, 1985, 1942, 1948, 1964, 1943,
     1949, 1965, 1970, 1972, 1989, 1950, 1966, 2016, 1951, 1967, 1996, 1974,
     1980, 1997, 1975, 1981, 2020, 2003, 1998, 2021, 1982, 1999, 3135, 1983,
     2012, 2028, 2007, 2013]
  , [     2029, 2034, 2036, 2994, 2014, 2030, 2974, 2015, 2031, 2975, 2038, 2044,
     2998, 2039, 2045, 2999, 3005, 3044, 3027, 2046, 3045, 3006, 2047, 3220,
     3007, 3036, 3052, 3031, 3037, 3053, 3058, 3060, 3228, 3038, 3054, 3229,
     3039, 3055, 3252, 3062, 3068, 3246, 3063, 3069, 3247, 3276, 3254, 3260,
     3070, 3255, 3261, 3071, 3283, 3278, 3301, 3262, 3279, 3358, 3263, 3292,
     3308, 3287, 3293, 3309]
  , [     3314, 3316, 3383, 3294, 3310, 3411, 3295, 3311, 3390, 3318, 3324, 3391,
     3319, 3325, 3415, 3421, 3437, 3442, 3326]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 403,
    maskSum lsU (getMask i) = i + 165 := by decide

theorem M_ok : ∀ i ∈ Finset.range 403,
    maskSum lsU (getMask i) = i + 165 := by
  intro i hi
  have hi' : i < 403 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 165 ≤ n → n ≤ 567 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 165), ?_⟩
  have h := M_ok (n - 165) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 165 ≤ n → n + 165 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 165 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 165 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (165 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3891415
