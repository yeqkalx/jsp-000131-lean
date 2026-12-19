import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 14, 16}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 14, 16}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `302` entries for the `12` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·217 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791416

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 14, 16}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 217

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (14, 1),
   (16, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (14, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (14, 1),
   (16, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (14, 2), (3, 5), (16, 2), (7, 3), (3, 6),
   (9, 3), (3, 7), (7, 4), (14, 3), (16, 3),
   (3, 8), (9, 4), (7, 5), (3, 9), (14, 4),
   (3, 10), (9, 5), (16, 4), (7, 6), (3, 11),
   (3, 12), (9, 6), (14, 5), (7, 7), (16, 5),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 518 + 217 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     830, 898, 854, 831, 860, 855, 876, 861, 912, 877, 902, 862,
     883, 878, 863, 909, 879, 916, 886, 910, 892, 887, 911, 893,
     918, 1078, 924, 894, 940, 925, 895, 941, 1109, 926, 947, 942,
     927, 966, 943, 972, 950, 1117, 956, 951, 980, 957, 974, 981,
     1119, 958, 1135, 982, 959, 988, 983, 1004, 989, 1149, 1005, 2071,
     990, 1011, 1006, 991]
  , [     1151, 1007, 2099, 1014, 1203, 1020, 1015, 1222, 1021, 1228, 1206, 2103,
     1022, 1207, 1236, 1023, 1230, 1237, 2178, 1214, 1299, 1238, 1215, 1244,
     1239, 1260, 1245, 2182, 1261, 1303, 1246, 1267, 1262, 1247, 2196, 1263,
     1331, 1270, 1311, 1276, 1271, 1356, 1277, 2204, 1340, 1335, 1278, 1341,
     1358, 1279, 2206, 1342, 1410, 1366, 1343, 1372, 1367, 1388, 1373, 1424,
     1389, 1414, 1374, 1395]
  , [     1390, 1375, 1421, 1391, 1428, 1398, 1422, 1404, 1399, 1423, 1405, 1430,
     2327, 1436, 1406, 1452, 1437, 1407, 1453, 2355, 1438, 1459, 1454, 1439,
     1478, 1455, 1484, 1462, 2359, 1468, 1463, 1492, 1469, 1486, 1493, 2434,
     1470, 1811, 1494, 1471, 1500, 1495, 1516, 1501, 2438, 1517, 1815, 1502,
     1523, 1518, 1503, 2452, 1519, 1843, 1526, 1823, 1532, 1527, 1868, 1533,
     2460, 1852, 1847, 1534]
  , [     1853, 1870, 1535, 2462, 1854, 1922, 1878, 1855, 1884, 1879, 1900, 1885,
     1936, 1901, 1926, 1886, 1907, 1902, 1887, 1933, 1903, 1940, 1910, 1934,
     1916, 1911, 1935, 1917, 1942, 2839, 1948, 1918, 1964, 1949, 1919, 1965,
     2867, 1950, 1971, 1966, 1951, 1990, 1967, 1996, 1974, 2871, 1980, 1975,
     2004, 1981, 1998, 2005, 2946, 1982, 2879, 2006, 1983, 2012, 2007, 2028,
     2013, 2950, 2029, 2931]
  , [     2014, 2035, 2030, 2015, 2964, 2031, 2958, 2038, 2935, 2044, 2039, 2966,
     2045, 2972, 2942, 2988, 2046, 2943, 2989, 2047, 2974, 2995, 2990, 2975,
     3014, 2991, 3020, 2998, 3165, 3004, 2999, 3028, 3005, 3022, 3029, 3167,
     3006, 3183, 3030, 3007, 3036, 3031, 3052, 3037, 3197, 3053]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 302,
    maskSum lsU (getMask i) = i + 217 := by decide

theorem M_ok : ∀ i ∈ Finset.range 302,
    maskSum lsU (getMask i) = i + 217 := by
  intro i hi
  have hi' : i < 302 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 217 ≤ n → n ≤ 518 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base3791416
