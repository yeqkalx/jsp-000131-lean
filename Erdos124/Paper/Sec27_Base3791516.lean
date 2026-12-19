import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 15, 16}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 15, 16}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `302` entries for the `12` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·232 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791516

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 15, 16}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 232

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (15, 1),
   (16, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (15, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (15, 1),
   (16, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (15, 2), (3, 5), (16, 2), (7, 3), (3, 6),
   (9, 3), (3, 7), (7, 4), (15, 3), (16, 3),
   (3, 8), (9, 4), (7, 5), (3, 9), (15, 4),
   (3, 10), (9, 5), (16, 4), (7, 6), (3, 11),
   (3, 12), (9, 6), (15, 5), (7, 7), (16, 5),
   (3, 13), (3, 14), (9, 7), (7, 8), (15, 6),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 533 + 232 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     863, 879, 930, 916, 886, 931, 892, 887, 1040, 893, 918, 934,
     924, 894, 935, 925, 895, 946, 965, 926, 942, 976, 927, 943,
     972, 967, 950, 973, 956, 951, 980, 957, 995, 981, 975, 958,
     1055, 982, 959, 988, 983, 999, 989, 1005, 1010, 1085, 990, 1006,
     1103, 991, 1007, 1110, 1087, 1014, 1111, 1020, 1015, 1133, 1021, 2125,
     1118, 1134, 1022, 1119]
  , [     1135, 1023, 1172, 1142, 1187, 1148, 1143, 2140, 1149, 1174, 1190, 1180,
     1150, 1191, 1181, 1151, 1202, 1221, 1182, 1198, 1232, 1183, 1199, 1228,
     1223, 1206, 1229, 1212, 1207, 1236, 1213, 1251, 1237, 1231, 1214, 1294,
     1238, 1215, 1244, 1239, 1255, 1245, 1261, 1266, 1303, 1246, 1262, 1325,
     1247, 1263, 1310, 1326, 1270, 1311, 1276, 1271, 1351, 1277, 1357, 1340,
     1335, 1278, 1341, 1379]
  , [     1279, 1359, 1342, 2287, 1366, 1343, 1372, 1367, 1383, 1373, 1389, 1394,
     2381, 1374, 1390, 2302, 1375, 1391, 1442, 1428, 1398, 1443, 1404, 1399,
     2396, 1405, 1430, 1446, 1436, 1406, 1447, 1437, 1407, 1458, 1477, 1438,
     1454, 1488, 1439, 1455, 1484, 1479, 1462, 1485, 1468, 1463, 1492, 1469,
     1507, 1493, 1487, 1470, 1806, 1494, 1471, 1500, 1495, 1511, 1501, 1517,
     1522, 1815, 1502, 1518]
  , [     1837, 1503, 1519, 1822, 1838, 1526, 1823, 1532, 1527, 1863, 1533, 1869,
     1852, 1847, 1534, 1853, 1891, 1535, 1871, 1854, 2543, 1878, 1855, 1884,
     1879, 1895, 1885, 1901, 1906, 2893, 1886, 1902, 2558, 1887, 1903, 1954,
     1940, 1910, 1955, 1916, 1911, 2908, 1917, 1942, 1958, 1948, 1918, 1959,
     1949, 1919, 1970, 1989, 1950, 1966, 2000, 1951, 1967, 1996, 1991, 1974,
     1997, 1980, 1975, 2004]
  , [     1981, 2019, 2005, 1999, 1982, 3013, 2006, 1983, 2012, 2007, 2023, 2013,
     2029, 2034, 3021, 2014, 2030, 3028, 2015, 2031, 3029, 3023, 2038, 3103,
     2044, 2039, 3036, 2045, 3047, 3037, 3053, 2046, 3133, 3038, 2047, 3151,
     3039, 3055, 3158, 3135, 3062, 3159, 3068, 3063, 3181, 3069]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 302,
    maskSum lsU (getMask i) = i + 232 := by decide

theorem M_ok : ∀ i ∈ Finset.range 302,
    maskSum lsU (getMask i) = i + 232 := by
  intro i hi
  have hi' : i < 302 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 232 ≤ n → n ≤ 533 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base3791516
