import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 9, 15, 17}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 9, 15, 17}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `319` entries for the `12` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·232 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3891517

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 9, 15, 17}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 232

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (9, 1), (15, 1),
   (17, 1), (3, 3), (8, 2), (3, 4), (9, 2),
   (15, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (9, 1), (15, 1),
   (17, 1), (3, 3), (8, 2), (3, 4), (9, 2),
   (15, 2), (3, 5), (17, 2), (8, 3), (3, 6),
   (9, 3), (3, 7), (15, 3), (8, 4), (17, 3),
   (3, 8), (9, 4), (3, 9), (8, 5), (15, 4),
   (3, 10), (9, 5), (17, 4), (3, 11), (8, 6),
   (3, 12), (9, 6), (15, 5), (17, 5), (3, 13),
   (8, 7), (3, 14), (9, 7), (15, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 550 + 232 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     878, 511, 898, 879, 1027, 899, 886, 892, 1040, 887, 893, 902,
     908, 1031, 903, 894, 1042, 914, 895, 930, 910, 917, 931, 911,
     961, 1046, 918, 924, 934, 919, 925, 935, 941, 965, 946, 926,
     976, 942, 927, 972, 943, 967, 973, 950, 956, 980, 951, 957,
     981, 995, 975, 1086, 958, 982, 988, 959, 983, 989, 999, 1005,
     1138, 1010, 990, 1134]
  , [     1006, 991, 1135, 1007, 1155, 1142, 1014, 1020, 1143, 1015, 1021, 1164,
     2157, 1159, 1150, 1022, 1170, 1151, 1023, 1166, 1173, 1187, 1167, 1217,
     2172, 1174, 1180, 1190, 1175, 1181, 1191, 1197, 1221, 1202, 1182, 1232,
     1198, 1183, 1228, 1199, 1223, 1229, 1206, 1212, 1236, 1207, 1213, 1237,
     1251, 1231, 1330, 1214, 1238, 1244, 1215, 1239, 1245, 1255, 1261, 1334,
     1266, 1246, 1335, 1262]
  , [     1247, 1379, 1263, 2255, 1342, 1270, 1276, 1343, 1271, 1277, 1383, 1389,
     2285, 1394, 1278, 2270, 1390, 1279, 1410, 1391, 2287, 1411, 1398, 1404,
     2300, 1399, 1405, 1414, 1420, 2413, 1415, 1406, 2302, 1426, 1407, 1442,
     1422, 1429, 1443, 1423, 1473, 2428, 1430, 1436, 1446, 1431, 1437, 1447,
     1453, 1477, 1458, 1438, 1488, 1454, 1439, 1484, 1455, 1479, 1485, 1462,
     1468, 1492, 1463, 1469]
  , [     1493, 1507, 1487, 1842, 1470, 1494, 1500, 1471, 1495, 1501, 1511, 1517,
     1846, 1522, 1502, 1847, 1518, 1503, 1891, 1519, 2511, 1854, 1526, 1532,
     1855, 1527, 1533, 1895, 1901, 2541, 1906, 1534, 2526, 1902, 1535, 1922,
     1903, 2543, 1923, 1910, 1916, 2556, 1911, 1917, 1926, 1932, 2925, 1927,
     1918, 2558, 1938, 1919, 1954, 1934, 1941, 1955, 1935, 1985, 2940, 1942,
     1948, 1958, 1943, 1949]
  , [     1959, 1965, 1989, 1970, 1950, 2000, 1966, 1951, 1996, 1967, 1991, 1997,
     1974, 1980, 2004, 1975, 1981, 2005, 2019, 1999, 3013, 1982, 2006, 2012,
     1983, 2007, 2013, 2023, 2029, 3021, 2034, 2014, 3028, 2030, 2015, 3029,
     2031, 3023, 3134, 2038, 2044, 3036, 2039, 2045, 3037, 3047, 3053, 3186,
     2046, 3038, 3182, 2047, 3039, 3183, 3055, 3203, 3190, 3062, 3068, 3191,
     3063, 3069, 3212]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 319,
    maskSum lsU (getMask i) = i + 232 := by decide

theorem M_ok : ∀ i ∈ Finset.range 319,
    maskSum lsU (getMask i) = i + 232 := by
  intro i hi
  have hi' : i < 319 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 232 ≤ n → n ≤ 550 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 232), ?_⟩
  have h := M_ok (n - 232) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 232 ≤ n → n + 232 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 232 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 232 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (232 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3891517
