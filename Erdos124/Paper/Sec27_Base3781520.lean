import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 8, 15, 20}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 8, 15, 20}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `411` entries for the `11` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·49 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3781520

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 8, 15, 20}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 49

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (8, 1), (3, 2), (15, 1),
   (20, 1), (3, 3), (7, 2), (8, 2), (3, 4),
   (15, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (8, 1), (3, 2), (15, 1),
   (20, 1), (3, 3), (7, 2), (8, 2), (3, 4),
   (15, 2), (3, 5), (7, 3), (20, 2), (8, 3),
   (3, 6), (3, 7), (7, 4), (15, 3), (8, 4),
   (3, 8), (20, 3), (7, 5), (3, 9), (8, 5),
   (15, 4), (3, 10), (7, 6), (20, 4), (3, 11),
   (8, 6), (3, 12), (15, 5), (7, 7), (3, 13),
   (8, 7), (20, 5), (3, 14), (7, 8), (15, 6),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 459 + 49 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     82, 54, 58, 60, 55, 59, 61, 104, 86, 90, 62, 87,
     91, 63, 106, 108, 103, 94, 109, 139, 95, 116, 110, 115,
     117, 111, 149, 143, 118, 122, 124, 119, 123, 125, 155, 157,
     170, 126, 167, 158, 127, 277, 159, 180, 174, 179, 181, 175,
     279, 210, 182, 186, 188, 183, 187, 189, 232, 214, 218, 190,
     215, 219, 191, 234]
  , [     236, 231, 222, 237, 311, 223, 244, 238, 243, 245, 239, 343,
     347, 246, 250, 252, 247, 251, 253, 395, 351, 372, 254, 371,
     373, 255, 405, 399, 374, 378, 380, 375, 379, 381, 411, 413,
     426, 382, 423, 414, 383, 629, 415, 436, 430, 435, 437, 431,
     631, 466, 438, 442, 444, 439, 443, 445, 488, 470, 474, 446,
     471, 475, 447, 490]
  , [     492, 487, 478, 493, 698, 479, 500, 494, 499, 501, 495, 730,
     702, 502, 506, 508, 503, 507, 509, 734, 749, 823, 510, 756,
     750, 511, 757, 751, 855, 859, 758, 762, 764, 759, 763, 765,
     907, 863, 884, 766, 883, 885, 767, 917, 911, 886, 890, 892,
     887, 891, 893, 923, 925, 938, 894, 935, 926, 895, 1027, 927,
     948, 942, 947, 949]
  , [     943, 1036, 978, 950, 954, 956, 951, 955, 957, 1000, 982, 986,
     958, 983, 987, 959, 1002, 1004, 999, 990, 1005, 1068, 991, 1012,
     1006, 1011, 1013, 1007, 1070, 1075, 1014, 1018, 1020, 1015, 1019, 1021,
     1084, 1079, 1083, 1022, 1128, 1110, 1023, 1086, 1111, 1115, 1087, 1130,
     1132, 1127, 1118, 1133, 1163, 1119, 1140, 1134, 1139, 1141, 1135, 1173,
     1167, 1142, 1146, 1148]
  , [     1143, 1147, 1149, 1179, 1181, 1194, 1150, 1191, 1182, 1151, 1301, 1183,
     1204, 1198, 1203, 1205, 1199, 1303, 1234, 1206, 1210, 1212, 1207, 1211,
     1213, 1256, 1238, 1242, 1214, 1239, 1243, 1215, 1258, 1260, 1255, 1246,
     1261, 1335, 1247, 1268, 1262, 1267, 1269, 1263, 1367, 1371, 1270, 1274,
     1276, 1271, 1275, 1277, 1419, 1375, 1396, 1278, 1395, 1397, 1279, 1429,
     1423, 1398, 1402, 1404]
  , [     1399, 1403, 1405, 1435, 1437, 1450, 1406, 1447, 1438, 1407, 1653, 1439,
     1460, 1454, 1459, 1461, 1455, 1655, 1490, 1462, 1466, 1468, 1463, 1467,
     1469, 1512, 1494, 1498, 1470, 1495, 1499, 1471, 1514, 1516, 1511, 1502,
     1517, 1722, 1503, 1524, 1518, 1523, 1525, 1519, 1754, 1726, 1526, 1530,
     1532, 1527, 1531, 1533, 1758, 1773, 1847, 1534, 1780, 1774, 1535, 1781,
     1775, 1879, 1883, 1782]
  , [     1786, 1788, 1783, 1787, 1789, 1931, 1887, 1908, 1790, 1907, 1909, 1791,
     1941, 1935, 1910, 1914, 1916, 1911, 1915, 1917, 1947, 1949, 1962, 1918,
     1959, 1950, 1919]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 411,
    maskSum lsU (getMask i) = i + 49 := by decide

theorem M_ok : ∀ i ∈ Finset.range 411,
    maskSum lsU (getMask i) = i + 49 := by
  intro i hi
  have hi' : i < 411 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 49 ≤ n → n ≤ 459 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 49), ?_⟩
  have h := M_ok (n - 49) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 49 ≤ n → n + 49 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 49 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 49 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (49 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3781520
