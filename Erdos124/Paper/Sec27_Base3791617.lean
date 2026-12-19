import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 16, 17}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 16, 17}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `313` entries for the `12` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·243 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791617

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 16, 17}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 243

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (16, 1),
   (17, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (3, 5), (16, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (16, 1),
   (17, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (3, 5), (16, 2), (17, 2), (7, 3), (3, 6),
   (9, 3), (3, 7), (7, 4), (16, 3), (17, 3),
   (3, 8), (9, 4), (7, 5), (3, 9), (3, 10),
   (9, 5), (16, 4), (17, 4), (7, 6), (3, 11),
   (3, 12), (9, 6), (7, 7), (16, 5), (17, 5),
   (3, 13), (3, 14), (9, 7), (7, 8), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 555 + 243 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     893, 934, 924, 919, 894, 925, 941, 895, 946, 926, 942, 947,
     927, 943, 967, 993, 973, 950, 978, 956, 951, 979, 957, 975,
     997, 1038, 958, 982, 998, 959, 983, 999, 989, 1005, 1052, 1010,
     990, 1006, 1011, 991, 1007, 1054, 1070, 1075, 1014, 1071, 1020, 1015,
     1101, 1021, 1106, 1084, 1079, 1022, 1085, 1103, 1023, 2079, 1086, 1110,
     1126, 1087, 1111, 1127]
  , [     1117, 1133, 1184, 1138, 1118, 1134, 1139, 1119, 1135, 1186, 1166, 1171,
     1142, 1167, 1148, 1143, 2162, 1149, 1190, 1180, 1175, 1150, 1181, 1197,
     1151, 1202, 1182, 1198, 1203, 1183, 1199, 1223, 1249, 1229, 1206, 1234,
     1212, 1207, 1235, 1213, 1231, 1253, 1294, 1214, 1238, 1254, 1215, 1239,
     1255, 1245, 1261, 1308, 1266, 1246, 1262, 1267, 1247, 1263, 1310, 1326,
     1331, 1270, 1327, 1276]
  , [     1271, 1357, 1277, 1362, 1340, 1335, 1278, 1341, 1359, 1279, 2294, 1342,
     1366, 1382, 1343, 1367, 1383, 1373, 1389, 1440, 1394, 1374, 1390, 1395,
     1375, 1391, 1442, 1422, 1427, 1398, 1423, 1404, 1399, 2418, 1405, 1446,
     1436, 1431, 1406, 1437, 1453, 1407, 1458, 1438, 1454, 1459, 1439, 1455,
     1479, 1505, 1485, 1462, 1490, 1468, 1463, 1491, 1469, 1487, 1509, 1806,
     1470, 1494, 1510, 1471]
  , [     1495, 1511, 1501, 1517, 1820, 1522, 1502, 1518, 1523, 1503, 1519, 1822,
     1838, 1843, 1526, 1839, 1532, 1527, 1869, 1533, 1874, 1852, 1847, 1534,
     1853, 1871, 1535, 2550, 1854, 1878, 1894, 1855, 1879, 1895, 1885, 1901,
     1952, 1906, 1886, 1902, 1907, 1887, 1903, 1954, 1934, 1939, 1910, 1935,
     1916, 1911, 2930, 1917, 1958, 1948, 1943, 1918, 1949, 1965, 1919, 1970,
     1950, 1966, 1971, 1951]
  , [     1967, 1991, 2017, 1997, 1974, 2002, 1980, 1975, 2003, 1981, 1999, 2021,
     2975, 1982, 2006, 2022, 1983, 2007, 2023, 2013, 2029, 3027, 2034, 2014,
     2030, 2035, 2015, 2031, 3046, 3007, 3031, 2038, 3037, 2044, 2039, 3058,
     2045, 3054, 3059, 3039, 2046, 3102, 3118, 2047, 3062, 3119, 3068, 3063,
     3149, 3069, 3154, 3132, 3127, 3070, 3133, 3151, 3071]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 313,
    maskSum lsU (getMask i) = i + 243 := by decide

theorem M_ok : ∀ i ∈ Finset.range 313,
    maskSum lsU (getMask i) = i + 243 := by
  intro i hi
  have hi' : i < 313 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 243 ≤ n → n ≤ 555 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 243), ?_⟩
  have h := M_ok (n - 243) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 243 ≤ n → n + 243 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 243 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 243 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (243 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3791617
