import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 4, 9, 23}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 4, 9, 23}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `411` entries for the `11` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·75 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base34923

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 4, 9, 23}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 75

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (9, 1), (4, 2),
   (23, 1), (3, 3), (4, 3), (3, 4), (9, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (9, 1), (4, 2),
   (23, 1), (3, 3), (4, 3), (3, 4), (9, 2),
   (3, 5), (4, 4), (23, 2), (3, 6), (9, 3),
   (4, 5), (3, 7), (4, 6), (3, 8), (9, 4),
   (23, 3), (4, 7), (3, 9), (3, 10), (9, 5),
   (4, 8), (3, 11), (4, 9), (23, 4), (3, 12),
   (9, 6), (4, 10), (3, 13), (4, 11), (3, 14),
   (9, 7), (23, 5), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 485 + 75 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     111, 133, 134, 117, 118, 135, 256, 119, 145, 124, 141, 142,
     125, 126, 143, 161, 127, 149, 150, 163, 194, 151, 263, 156,
     165, 166, 157, 158, 167, 198, 159, 177, 178, 173, 174, 179,
     210, 175, 206, 211, 181, 182, 225, 226, 183, 214, 188, 287,
     215, 189, 190, 229, 230, 191, 222, 231, 339, 223, 241, 242,
     237, 238, 243, 316]
  , [     239, 343, 317, 245, 246, 358, 319, 247, 359, 252, 351, 369,
     253, 254, 366, 371, 255, 367, 389, 390, 373, 374, 391, 768,
     375, 401, 380, 397, 398, 381, 382, 399, 417, 383, 405, 406,
     419, 450, 407, 775, 412, 421, 422, 413, 414, 423, 454, 415,
     433, 434, 429, 430, 435, 466, 431, 462, 467, 437, 438, 481,
     482, 439, 470, 444]
  , [     799, 471, 445, 446, 485, 486, 447, 478, 487, 851, 479, 497,
     498, 493, 494, 499, 828, 495, 855, 829, 501, 502, 870, 831,
     503, 871, 508, 863, 881, 509, 510, 878, 883, 511, 879, 901,
     902, 885, 886, 903, 1024, 887, 913, 892, 909, 910, 893, 894,
     911, 929, 895, 917, 918, 931, 962, 919, 1031, 924, 933, 934,
     925, 926, 935, 966]
  , [     927, 945, 946, 941, 942, 947, 978, 943, 974, 979, 949, 950,
     993, 994, 951, 982, 956, 1055, 983, 957, 958, 997, 998, 959,
     990, 999, 1107, 991, 1009, 1010, 1005, 1006, 1011, 1084, 1007, 1111,
     1085, 1013, 1014, 1126, 1087, 1015, 1127, 1020, 1119, 1137, 1021, 1022,
     1134, 1139, 1023, 1135, 1157, 1158, 1141, 1142, 1159, 1280, 1143, 1169,
     1148, 1165, 1166, 1149]
  , [     1150, 1167, 1185, 1151, 1173, 1174, 1187, 1218, 1175, 1287, 1180, 1189,
     1190, 1181, 1182, 1191, 1222, 1183, 1201, 1202, 1197, 1198, 1203, 1234,
     1199, 1230, 1235, 1205, 1206, 1249, 1250, 1207, 1238, 1212, 1311, 1239,
     1213, 1214, 1253, 1254, 1215, 1246, 1255, 1363, 1247, 1265, 1266, 1261,
     1262, 1267, 1340, 1263, 1367, 1341, 1269, 1270, 1382, 1343, 1271, 1383,
     1276, 1375, 1393, 1277]
  , [     1278, 1390, 1395, 1279, 1391, 1413, 1414, 1397, 1398, 1415, 1792, 1399,
     1425, 1404, 1421, 1422, 1405, 1406, 1423, 1441, 1407, 1429, 1430, 1443,
     1474, 1431, 1799, 1436, 1445, 1446, 1437, 1438, 1447, 1478, 1439, 1457,
     1458, 1453, 1454, 1459, 1490, 1455, 1486, 1491, 1461, 1462, 1505, 1506,
     1463, 1494, 1468, 1823, 1495, 1469, 1470, 1509, 1510, 1471, 1502, 1511,
     1875, 1503, 1521, 1522]
  , [     1517, 1518, 1523, 1852, 1519, 1879, 1853, 1525, 1526, 1894, 1855, 1527,
     1895, 1532, 1887, 1905, 1533, 1534, 1902, 1907, 1535, 1903, 1925, 1926,
     1909, 1910, 1927]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 411,
    maskSum lsU (getMask i) = i + 75 := by decide

theorem M_ok : ∀ i ∈ Finset.range 411,
    maskSum lsU (getMask i) = i + 75 := by
  intro i hi
  have hi' : i < 411 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 75 ≤ n → n ≤ 485 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 75), ?_⟩
  have h := M_ok (n - 75) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 75 ≤ n → n + 75 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 75 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 75 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (75 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

/-- A concrete instance: `D = {3, 4, 9, 23}`. -/
def D₁ : Finset ℕ := {3, 4, 9, 23}

theorem sigma_D₁ : ∑ d ∈ D₁, (d - 1 : ℚ)⁻¹ = 265 / 264 := by
  unfold D₁; norm_num

theorem B_D₁ : ∑ d ∈ D₁, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 1321 / 264 := by
  unfold D₁; norm_num

theorem erdos124_D₁ : ∀ᶠ n in atTop, n ∈ ∑ d ∈ D₁, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_contains (D := D₁) (by decide) (by decide) ?_ ?_
  · rw [sigma_D₁]; norm_num
  · rw [B_D₁, sigma_D₁]; norm_num

end Erdos124.Paper.Base34923
