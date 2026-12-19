import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 8, 18, 20}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 8, 18, 20}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `484` entries for the `11` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·23 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3781820

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 8, 18, 20}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 23

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (8, 1), (3, 2), (18, 1),
   (20, 1), (3, 3), (7, 2), (8, 2), (3, 4),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (8, 1), (3, 2), (18, 1),
   (20, 1), (3, 3), (7, 2), (8, 2), (3, 4),
   (3, 5), (18, 2), (7, 3), (20, 2), (8, 3),
   (3, 6), (3, 7), (7, 4), (8, 4), (18, 3),
   (3, 8), (20, 3), (7, 5), (3, 9), (8, 5),
   (3, 10), (18, 4), (7, 6), (20, 4), (3, 11),
   (8, 6), (3, 12), (7, 7), (3, 13), (18, 5),
   (8, 7), (20, 5), (3, 14), (7, 8), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 506 + 23 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     33, 14, 18, 20, 15, 19, 21, 25, 37, 41, 22, 26,
     28, 23, 27, 29, 43, 45, 49, 30, 74, 46, 31, 52,
     47, 51, 53, 57, 78, 82, 54, 58, 60, 55, 59, 61,
     105, 86, 90, 62, 87, 91, 63, 107, 109, 113, 94, 145,
     110, 95, 116, 111, 115, 117, 121, 149, 153, 118, 122, 124,
     119, 123, 125, 155]
  , [     157, 171, 126, 177, 158, 127, 174, 159, 180, 175, 179, 181,
     185, 206, 210, 182, 186, 188, 183, 187, 189, 233, 214, 218,
     190, 215, 219, 191, 235, 237, 241, 222, 316, 238, 223, 244,
     239, 243, 245, 249, 343, 347, 246, 250, 252, 247, 251, 253,
     366, 351, 372, 254, 371, 373, 255, 405, 409, 374, 378, 380,
     375, 379, 381, 411]
  , [     413, 427, 382, 433, 414, 383, 430, 415, 436, 431, 435, 437,
     441, 462, 466, 438, 442, 444, 439, 443, 445, 489, 470, 474,
     446, 471, 475, 447, 491, 493, 497, 478, 694, 494, 479, 500,
     495, 499, 501, 505, 730, 702, 502, 506, 508, 503, 507, 509,
     734, 828, 750, 510, 756, 751, 511, 757, 761, 855, 859, 758,
     762, 764, 759, 763]
  , [     765, 878, 863, 884, 766, 883, 885, 767, 917, 921, 886, 890,
     892, 887, 891, 893, 923, 925, 939, 894, 945, 926, 895, 942,
     927, 948, 943, 947, 949, 953, 974, 978, 950, 954, 956, 951,
     955, 957, 1001, 982, 986, 958, 983, 987, 959, 1003, 1005, 1009,
     990, 1041, 1006, 991, 1012, 1007, 1011, 1013, 1017, 1045, 1049, 1014,
     1018, 1020, 1015, 1019]
  , [     1021, 1051, 1053, 1067, 1022, 1073, 1054, 1023, 1070, 1055, 1076, 1071,
     1075, 1077, 1081, 1102, 1106, 1078, 1082, 1084, 1079, 1083, 1085, 1129,
     1110, 1114, 1086, 1111, 1115, 1087, 1131, 1133, 1137, 1118, 1169, 1134,
     1119, 1140, 1135, 1139, 1141, 1145, 1173, 1177, 1142, 1146, 1148, 1143,
     1147, 1149, 1179, 1181, 1195, 1150, 1201, 1182, 1151, 1198, 1183, 1204,
     1199, 1203, 1205, 1209]
  , [     1230, 1234, 1206, 1210, 1212, 1207, 1211, 1213, 1257, 1238, 1242, 1214,
     1239, 1243, 1215, 1259, 1261, 1265, 1246, 1340, 1262, 1247, 1268, 1263,
     1267, 1269, 1273, 1367, 1371, 1270, 1274, 1276, 1271, 1275, 1277, 1390,
     1375, 1396, 1278, 1395, 1397, 1279, 1429, 1433, 1398, 1402, 1404, 1399,
     1403, 1405, 1435, 1437, 1451, 1406, 1457, 1438, 1407, 1454, 1439, 1460,
     1455, 1459, 1461, 1465]
  , [     1486, 1490, 1462, 1466, 1468, 1463, 1467, 1469, 1513, 1494, 1498, 1470,
     1495, 1499, 1471, 1515, 1517, 1521, 1502, 1718, 1518, 1503, 1524, 1519,
     1523, 1525, 1529, 1754, 1726, 1526, 1530, 1532, 1527, 1531, 1533, 1758,
     1852, 1774, 1534, 1780, 1775, 1535, 1781, 1785, 1879, 1883, 1782, 1786,
     1788, 1783, 1787, 1789, 1902, 1887, 1908, 1790, 1907, 1909, 1791, 1941,
     1945, 1910, 1914, 1916]
  , [     1911, 1915, 1917, 1947, 1949, 1963, 1918, 1969, 1950, 1919, 1966, 1951,
     1972, 1967, 1971, 1973, 1977, 1998, 2002, 1974, 1978, 1980, 1975, 1979,
     1981, 2025, 2006, 2010, 1982, 2007, 2011, 1983, 2027, 2029, 2033, 2014]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 484,
    maskSum lsU (getMask i) = i + 23 := by decide

theorem M_ok : ∀ i ∈ Finset.range 484,
    maskSum lsU (getMask i) = i + 23 := by
  intro i hi
  have hi' : i < 484 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 23 ≤ n → n ≤ 506 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 23), ?_⟩
  have h := M_ok (n - 23) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 23 ≤ n → n + 23 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 23 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 23 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (23 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3781820
