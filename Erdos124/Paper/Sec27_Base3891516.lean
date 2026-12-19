import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 9, 15, 16}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 9, 15, 16}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `302` entries for the `12` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·240 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3891516

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 9, 15, 16}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 240

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (9, 1), (15, 1),
   (16, 1), (3, 3), (8, 2), (3, 4), (9, 2),
   (15, 2), (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (9, 1), (15, 1),
   (16, 1), (3, 3), (8, 2), (3, 4), (9, 2),
   (15, 2), (3, 5), (16, 2), (8, 3), (3, 6),
   (9, 3), (3, 7), (15, 3), (8, 4), (16, 3),
   (3, 8), (9, 4), (3, 9), (8, 5), (15, 4),
   (3, 10), (9, 5), (16, 4), (3, 11), (8, 6),
   (3, 12), (9, 6), (15, 5), (16, 5), (3, 13),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 541 + 240 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     887, 893, 928, 902, 908, 929, 894, 909, 1042, 895, 916, 932,
     910, 917, 933, 911, 961, 944, 918, 924, 940, 919, 925, 941,
     963, 946, 948, 926, 942, 949, 927, 943, 993, 967, 950, 956,
     978, 951, 957, 974, 981, 997, 975, 958, 1008, 982, 959, 1004,
     983, 989, 1005, 1138, 1010, 1012, 990, 1006, 1013, 991, 1007, 2127,
     1142, 1014, 1020, 1143]
  , [     1015, 1021, 1158, 1164, 1185, 1150, 1022, 2142, 1151, 1023, 1188, 1166,
     1173, 1189, 1167, 1217, 1200, 1174, 1180, 1196, 1175, 1181, 1197, 1219,
     1202, 1204, 1182, 1198, 1205, 1183, 1199, 1249, 1223, 1206, 1212, 1234,
     1207, 1213, 1230, 1237, 1253, 1231, 1214, 1264, 1238, 1215, 1260, 1239,
     1245, 1261, 1334, 1266, 1268, 1246, 1262, 1269, 1247, 1263, 1359, 1342,
     1270, 1276, 1343, 1271]
  , [     1277, 1373, 1389, 2285, 1394, 1278, 1374, 1390, 1279, 1375, 1391, 1412,
     2383, 1398, 1404, 2300, 1399, 1405, 1440, 1414, 1420, 1441, 1406, 1421,
     2398, 1407, 1428, 1444, 1422, 1429, 1445, 1423, 1473, 1456, 1430, 1436,
     1452, 1431, 1437, 1453, 1475, 1458, 1460, 1438, 1454, 1461, 1439, 1455,
     1505, 1479, 1462, 1468, 1490, 1463, 1469, 1486, 1493, 1509, 1487, 1470,
     1520, 1494, 1471, 1516]
  , [     1495, 1501, 1517, 1846, 1522, 1524, 1502, 1518, 1525, 1503, 1519, 1871,
     1854, 1526, 1532, 1855, 1527, 1533, 1885, 1901, 2541, 1906, 1534, 1886,
     1902, 1535, 1887, 1903, 1924, 2895, 1910, 1916, 2556, 1911, 1917, 1952,
     1926, 1932, 1953, 1918, 1933, 2910, 1919, 1940, 1956, 1934, 1941, 1957,
     1935, 1985, 1968, 1942, 1948, 1964, 1943, 1949, 1965, 1987, 1970, 1972,
     1950, 1966, 1973, 1951]
  , [     1967, 2017, 1991, 1974, 1980, 2002, 1975, 1981, 1998, 2005, 2021, 1999,
     1982, 2032, 2006, 1983, 2028, 2007, 2013, 2029, 3015, 2034, 2036, 2014,
     2030, 2037, 2015, 2031, 3045, 3023, 2038, 2044, 3030, 2039, 2045, 3031,
     3037, 3053, 3186, 2046, 3060, 3038, 2047, 3061, 3039, 3055]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 302,
    maskSum lsU (getMask i) = i + 240 := by decide

theorem M_ok : ∀ i ∈ Finset.range 302,
    maskSum lsU (getMask i) = i + 240 := by
  intro i hi
  have hi' : i < 302 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 240 ≤ n → n ≤ 541 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 240), ?_⟩
  have h := M_ok (n - 240) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 240 ≤ n → n + 240 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 240 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 240 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (240 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3891516
