import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 24, 29}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 24, 29}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `433` entries for the `11` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·65 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3792429

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 24, 29}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 65

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (24, 1),
   (3, 3), (29, 1), (7, 2), (3, 4), (9, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (24, 1),
   (3, 3), (29, 1), (7, 2), (3, 4), (9, 2),
   (3, 5), (7, 3), (24, 2), (3, 6), (9, 3),
   (29, 2), (3, 7), (7, 4), (3, 8), (9, 4),
   (24, 3), (7, 5), (3, 9), (29, 3), (3, 10),
   (9, 5), (7, 6), (3, 11), (24, 4), (3, 12),
   (9, 6), (29, 4), (7, 7), (3, 13), (3, 14),
   (9, 7), (7, 8), (24, 5), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 497 + 65 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     85, 99, 54, 101, 60, 55, 92, 61, 144, 93, 103, 62,
     109, 94, 63, 112, 95, 148, 113, 111, 149, 163, 114, 165,
     116, 115, 156, 117, 261, 157, 167, 118, 173, 124, 119, 176,
     125, 208, 177, 175, 126, 207, 178, 127, 180, 179, 212, 181,
     321, 213, 227, 182, 229, 188, 183, 220, 189, 325, 221, 231,
     190, 237, 222, 191]
  , [     240, 223, 333, 241, 239, 336, 305, 242, 337, 244, 243, 353,
     245, 307, 340, 309, 246, 341, 252, 247, 357, 253, 311, 348,
     317, 254, 349, 359, 255, 365, 350, 319, 368, 351, 404, 369,
     367, 405, 419, 370, 421, 372, 371, 412, 373, 773, 413, 423,
     374, 429, 380, 375, 432, 381, 464, 433, 431, 382, 463, 434,
     383, 436, 435, 468]
  , [     437, 833, 469, 483, 438, 485, 444, 439, 476, 445, 837, 477,
     487, 446, 493, 478, 447, 496, 479, 845, 497, 495, 848, 817,
     498, 849, 500, 499, 865, 501, 819, 852, 821, 502, 853, 508,
     503, 869, 509, 823, 860, 829, 510, 861, 871, 511, 877, 862,
     831, 880, 863, 916, 881, 879, 917, 931, 882, 933, 884, 883,
     924, 885, 1029, 925]
  , [     935, 886, 941, 892, 887, 944, 893, 976, 945, 943, 894, 975,
     946, 895, 948, 947, 980, 949, 1089, 981, 995, 950, 997, 956,
     951, 988, 957, 1093, 989, 999, 958, 1005, 990, 959, 1008, 991,
     1101, 1009, 1007, 1104, 1073, 1010, 1105, 1012, 1011, 1121, 1013, 1075,
     1108, 1077, 1014, 1109, 1020, 1015, 1125, 1021, 1079, 1116, 1085, 1022,
     1117, 1127, 1023, 1133]
  , [     1118, 1087, 1136, 1119, 1172, 1137, 1135, 1173, 1187, 1138, 1189, 1140,
     1139, 1180, 1141, 1285, 1181, 1191, 1142, 1197, 1148, 1143, 1200, 1149,
     1232, 1201, 1199, 1150, 1231, 1202, 1151, 1204, 1203, 1236, 1205, 1345,
     1237, 1251, 1206, 1253, 1212, 1207, 1244, 1213, 1349, 1245, 1255, 1214,
     1261, 1246, 1215, 1264, 1247, 1357, 1265, 1263, 1360, 1329, 1266, 1361,
     1268, 1267, 1377, 1269]
  , [     1331, 1364, 1333, 1270, 1365, 1276, 1271, 1381, 1277, 1335, 1372, 1341,
     1278, 1373, 1383, 1279, 1389, 1374, 1343, 1392, 1375, 1428, 1393, 1391,
     1429, 1443, 1394, 1445, 1396, 1395, 1436, 1397, 1797, 1437, 1447, 1398,
     1453, 1404, 1399, 1456, 1405, 1488, 1457, 1455, 1406, 1487, 1458, 1407,
     1460, 1459, 1492, 1461, 1857, 1493, 1507, 1462, 1509, 1468, 1463, 1500,
     1469, 1861, 1501, 1511]
  , [     1470, 1517, 1502, 1471, 1520, 1503, 1869, 1521, 1519, 1872, 1841, 1522,
     1873, 1524, 1523, 1889, 1525, 1843, 1876, 1845, 1526, 1877, 1532, 1527,
     1893, 1533, 1847, 1884, 1853, 1534, 1885, 1895, 1535, 1901, 1886, 1855,
     1904, 1887, 1940, 1905, 1903, 1941, 1955, 1906, 1957, 1908, 1907, 1948,
     1909]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 433,
    maskSum lsU (getMask i) = i + 65 := by decide

theorem M_ok : ∀ i ∈ Finset.range 433,
    maskSum lsU (getMask i) = i + 65 := by
  intro i hi
  have hi' : i < 433 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 65 ≤ n → n ≤ 497 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 65), ?_⟩
  have h := M_ok (n - 65) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 65 ≤ n → n + 65 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 65 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 65 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (65 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3792429
