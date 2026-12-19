import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 21, 27}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 21, 27}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `414` entries for the `11` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·72 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3792127

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 21, 27}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 72

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (21, 1),
   (3, 3), (27, 1), (7, 2), (3, 4), (9, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (21, 1),
   (3, 3), (27, 1), (7, 2), (3, 4), (9, 2),
   (3, 5), (7, 3), (21, 2), (3, 6), (9, 3),
   (27, 2), (3, 7), (7, 4), (3, 8), (9, 4),
   (21, 3), (7, 5), (3, 9), (27, 3), (3, 10),
   (9, 5), (7, 6), (3, 11), (21, 4), (3, 12),
   (9, 6), (27, 4), (7, 7), (3, 13), (21, 5),
   (3, 14), (9, 7), (7, 8), (3, 15), (27, 5)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 485 + 72 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     108, 62, 142, 109, 63, 143, 113, 110, 147, 256, 111, 162,
     116, 115, 150, 117, 156, 151, 260, 118, 166, 124, 119, 158,
     125, 173, 159, 268, 126, 174, 269, 127, 175, 273, 180, 179,
     288, 181, 226, 276, 228, 182, 277, 188, 183, 292, 189, 230,
     284, 236, 190, 285, 237, 191, 300, 241, 238, 301, 287, 239,
     305, 244, 243, 352]
  , [     245, 386, 308, 307, 246, 309, 252, 247, 356, 253, 390, 316,
     311, 254, 317, 358, 255, 364, 318, 398, 365, 319, 399, 369,
     366, 403, 768, 367, 418, 372, 371, 406, 373, 412, 407, 772,
     374, 422, 380, 375, 414, 381, 429, 415, 780, 382, 430, 781,
     383, 431, 785, 436, 435, 800, 437, 482, 788, 484, 438, 789,
     444, 439, 804, 445]
  , [     486, 796, 492, 446, 797, 493, 447, 812, 497, 494, 813, 799,
     495, 817, 500, 499, 864, 501, 898, 820, 819, 502, 821, 508,
     503, 868, 509, 902, 828, 823, 510, 829, 870, 511, 876, 830,
     910, 877, 831, 911, 881, 878, 915, 1024, 879, 930, 884, 883,
     918, 885, 924, 919, 1028, 886, 934, 892, 887, 926, 893, 941,
     927, 1036, 894, 942]
  , [     1037, 895, 943, 1041, 948, 947, 1056, 949, 994, 1044, 996, 950,
     1045, 956, 951, 1060, 957, 998, 1052, 1004, 958, 1053, 1005, 959,
     1068, 1009, 1006, 1069, 1055, 1007, 1073, 1012, 1011, 1120, 1013, 1154,
     1076, 1075, 1014, 1077, 1020, 1015, 1124, 1021, 1158, 1084, 1079, 1022,
     1085, 1126, 1023, 1132, 1086, 1166, 1133, 1087, 1167, 1137, 1134, 1171,
     1280, 1135, 1186, 1140]
  , [     1139, 1174, 1141, 1180, 1175, 1284, 1142, 1190, 1148, 1143, 1182, 1149,
     1197, 1183, 1292, 1150, 1198, 1293, 1151, 1199, 1297, 1204, 1203, 1312,
     1205, 1250, 1300, 1252, 1206, 1301, 1212, 1207, 1316, 1213, 1254, 1308,
     1260, 1214, 1309, 1261, 1215, 1324, 1265, 1262, 1325, 1311, 1263, 1329,
     1268, 1267, 1376, 1269, 1410, 1332, 1331, 1270, 1333, 1276, 1271, 1380,
     1277, 1414, 1340, 1335]
  , [     1278, 1341, 1382, 1279, 1388, 1342, 1422, 1389, 1343, 1423, 1393, 1390,
     1427, 1792, 1391, 1442, 1396, 1395, 1430, 1397, 1436, 1431, 1796, 1398,
     1446, 1404, 1399, 1438, 1405, 1453, 1439, 1804, 1406, 1454, 1805, 1407,
     1455, 1809, 1460, 1459, 1824, 1461, 1506, 1812, 1508, 1462, 1813, 1468,
     1463, 1828, 1469, 1510, 1820, 1516, 1470, 1821, 1517, 1471, 1836, 1521,
     1518, 1837, 1823, 1519]
  , [     1841, 1524, 1523, 1888, 1525, 1922, 1844, 1843, 1526, 1845, 1532, 1527,
     1892, 1533, 1926, 1852, 1847, 1534, 1853, 1894, 1535, 1900, 1854, 1934,
     1901, 1855, 1935, 1905, 1902, 1939]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 414,
    maskSum lsU (getMask i) = i + 72 := by decide

theorem M_ok : ∀ i ∈ Finset.range 414,
    maskSum lsU (getMask i) = i + 72 := by
  intro i hi
  have hi' : i < 414 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 72 ≤ n → n ≤ 485 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 72), ?_⟩
  have h := M_ok (n - 72) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 72 ≤ n → n + 72 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 72 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 72 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (72 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3792127
