import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 6, 8, 9, 15}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 6, 8, 9, 15}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `424` entries for the `11` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·48 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base468915

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 6, 8, 9, 15}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 48

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (8, 1), (9, 1), (15, 1),
   (4, 2), (6, 2), (4, 3), (8, 2), (9, 2),
   (6, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (8, 1), (9, 1), (15, 1),
   (4, 2), (6, 2), (4, 3), (8, 2), (9, 2),
   (6, 3), (15, 2), (4, 4), (8, 3), (9, 3),
   (4, 5), (6, 4), (15, 3), (4, 6), (8, 4),
   (9, 4), (6, 5), (4, 7), (8, 5), (6, 6),
   (15, 4), (9, 5), (4, 8), (4, 9), (8, 6),
   (6, 7), (9, 6), (15, 5), (4, 10), (6, 8),
   (8, 7), (4, 11), (9, 7), (6, 9), (15, 6)]

theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide

theorem D₀_nonempty : D₀.Nonempty := by decide

theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ 12 := by decide

theorem bound_Y : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < Y → p.2 < 12 := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ 12 ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)
  have := pow_ge p.1 h1
  unfold labelWeight at h3
  omega

theorem labelsBelow_Y : labelsBelow D₀ 1 Y =
    (D₀ ×ˢ Finset.range 12).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < Y) :=
  labelsBelow_eq_of_range bound_Y (by decide)

theorem labelsBelow_eq : labelsBelow D₀ 1 Y = lsAll.toFinset := by
  rw [labelsBelow_Y]; decide

theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ 1 Y := by
  rw [labelsBelow_eq]; decide

theorem lsU_nodup : lsU.Nodup := by decide

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 471 + 48 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     60, 55, 59, 74, 61, 76, 62, 75, 97, 77, 63, 78,
     88, 83, 99, 79, 89, 86, 90, 106, 92, 87, 91, 107,
     93, 109, 94, 110, 120, 115, 95, 111, 121, 118, 122, 139,
     124, 119, 123, 142, 125, 147, 126, 143, 153, 150, 127, 170,
     156, 151, 155, 171, 157, 173, 158, 174, 184, 179, 159, 175,
     185, 182, 186, 538]
  , [     188, 183, 187, 202, 189, 204, 190, 203, 225, 205, 191, 206,
     216, 211, 227, 207, 217, 214, 218, 234, 220, 215, 219, 235,
     221, 237, 222, 238, 248, 243, 223, 239, 249, 246, 250, 395,
     252, 247, 251, 398, 253, 403, 254, 399, 409, 406, 255, 426,
     412, 407, 411, 427, 413, 429, 414, 430, 440, 435, 415, 431,
     441, 438, 442, 639]
  , [     444, 439, 443, 458, 445, 460, 446, 459, 481, 461, 447, 462,
     472, 467, 483, 463, 473, 470, 474, 490, 476, 471, 475, 491,
     477, 493, 478, 494, 504, 499, 479, 495, 505, 502, 506, 730,
     508, 503, 507, 731, 509, 733, 510, 734, 750, 760, 511, 735,
     751, 761, 758, 762, 907, 764, 759, 763, 910, 765, 915, 766,
     911, 921, 918, 767]
  , [     938, 924, 919, 923, 939, 925, 941, 926, 942, 952, 947, 927,
     943, 953, 950, 954, 1080, 956, 951, 955, 970, 957, 972, 958,
     971, 993, 973, 959, 974, 984, 979, 995, 975, 985, 982, 986,
     1002, 988, 983, 987, 1003, 989, 1005, 990, 1006, 1016, 1011, 991,
     1007, 1017, 1014, 1018, 1144, 1020, 1015, 1019, 1145, 1021, 1146, 1022,
     1148, 1143, 1147, 1023]
  , [     1149, 1171, 1150, 1167, 1177, 1174, 1151, 1194, 1180, 1175, 1179, 1195,
     1181, 1197, 1182, 1198, 1208, 1203, 1183, 1199, 1209, 1206, 1210, 1562,
     1212, 1207, 1211, 1226, 1213, 1228, 1214, 1227, 1249, 1229, 1215, 1230,
     1240, 1235, 1251, 1231, 1241, 1238, 1242, 1258, 1244, 1239, 1243, 1259,
     1245, 1261, 1246, 1262, 1272, 1267, 1247, 1263, 1273, 1270, 1274, 1419,
     1276, 1271, 1275, 1422]
  , [     1277, 1427, 1278, 1423, 1433, 1430, 1279, 1450, 1436, 1431, 1435, 1451,
     1437, 1453, 1438, 1454, 1464, 1459, 1439, 1455, 1465, 1462, 1466, 1663,
     1468, 1463, 1467, 1482, 1469, 1484, 1470, 1483, 1505, 1485, 1471, 1486,
     1496, 1491, 1507, 1487, 1497, 1494, 1498, 1514, 1500, 1495, 1499, 1515,
     1501, 1517, 1502, 1518, 1528, 1523, 1503, 1519, 1529, 1526, 1530, 1754,
     1532, 1527, 1531, 1755]
  , [     1533, 1757, 1534, 1758, 1774, 1784, 1535, 1759, 1775, 1785, 1782, 1786,
     1931, 1788, 1783, 1787, 1934, 1789, 1939, 1790, 1935, 1945, 1942, 1791,
     1962, 1948, 1943, 1947, 1963, 1949, 1965, 1950, 1966, 1976, 1971, 1951,
     1967, 1977, 1974, 1978]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 424,
    maskSum lsU (getMask i) = i + 48 := by decide

theorem M_ok : ∀ i ∈ Finset.range 424,
    maskSum lsU (getMask i) = i + 48 := by
  intro i hi
  have hi' : i < 424 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 48 ≤ n → n ≤ 471 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 48), ?_⟩
  have h := M_ok (n - 48) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 48 ≤ n → n + 48 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 48 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 48 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (48 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base468915
