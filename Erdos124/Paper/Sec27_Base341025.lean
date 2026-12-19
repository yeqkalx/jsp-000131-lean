import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 4, 10, 25}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 4, 10, 25}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `423` entries for the `11` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·80 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base341025

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 4, 10, 25}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 80

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (10, 1), (4, 2),
   (25, 1), (3, 3), (4, 3), (3, 4), (10, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (10, 1), (4, 2),
   (25, 1), (3, 3), (4, 3), (3, 4), (10, 2),
   (3, 5), (4, 4), (25, 2), (3, 6), (10, 3),
   (4, 5), (3, 7), (4, 6), (3, 8), (10, 4),
   (25, 3), (4, 7), (3, 9), (3, 10), (4, 8),
   (10, 5), (3, 11), (4, 9), (25, 4), (3, 12),
   (10, 6), (4, 10), (3, 13), (4, 11), (3, 14),
   (25, 5), (10, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 502 + 80 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     117, 118, 122, 140, 119, 123, 141, 124, 259, 148, 125, 126,
     149, 150, 127, 194, 151, 155, 164, 156, 196, 165, 157, 158,
     198, 167, 159, 199, 172, 178, 204, 173, 174, 205, 180, 175,
     212, 181, 182, 186, 214, 183, 187, 215, 188, 228, 220, 189,
     190, 221, 222, 191, 231, 223, 309, 236, 242, 342, 237, 238,
     343, 244, 239, 348]
  , [     245, 246, 250, 350, 247, 251, 351, 252, 364, 370, 253, 254,
     366, 389, 255, 367, 572, 373, 374, 378, 396, 375, 379, 397,
     380, 607, 404, 381, 382, 405, 406, 383, 450, 407, 411, 420,
     412, 452, 421, 413, 414, 454, 423, 415, 455, 428, 434, 460,
     429, 430, 461, 436, 431, 468, 437, 438, 442, 470, 439, 443,
     471, 444, 484, 476]
  , [     445, 446, 477, 478, 447, 487, 479, 687, 492, 498, 694, 493,
     494, 695, 500, 495, 700, 501, 502, 506, 702, 503, 507, 703,
     508, 735, 821, 509, 510, 854, 749, 511, 855, 756, 751, 860,
     757, 758, 762, 862, 759, 763, 863, 764, 876, 882, 765, 766,
     878, 901, 767, 879, 1035, 885, 886, 890, 908, 887, 891, 909,
     892, 1039, 916, 893]
  , [     894, 917, 918, 895, 962, 919, 923, 932, 924, 964, 933, 925,
     926, 966, 935, 927, 967, 940, 946, 972, 941, 942, 973, 948,
     943, 980, 949, 950, 954, 982, 951, 955, 983, 956, 996, 988,
     957, 958, 989, 990, 959, 999, 991, 1138, 1004, 1010, 1134, 1005,
     1006, 1135, 1012, 1007, 1142, 1013, 1014, 1018, 1147, 1015, 1019, 1283,
     1020, 1149, 1150, 1021]
  , [     1022, 1151, 1218, 1023, 1179, 1188, 1180, 1220, 1189, 1181, 1182, 1222,
     1191, 1183, 1223, 1196, 1202, 1228, 1197, 1198, 1229, 1204, 1199, 1236,
     1205, 1206, 1210, 1238, 1207, 1211, 1239, 1212, 1252, 1244, 1213, 1214,
     1245, 1246, 1215, 1255, 1247, 1333, 1260, 1266, 1366, 1261, 1262, 1367,
     1268, 1263, 1372, 1269, 1270, 1274, 1374, 1271, 1275, 1375, 1276, 1388,
     1394, 1277, 1278, 1390]
  , [     1413, 1279, 1391, 1596, 1397, 1398, 1402, 1420, 1399, 1403, 1421, 1404,
     1631, 1428, 1405, 1406, 1429, 1430, 1407, 1474, 1431, 1435, 1444, 1436,
     1476, 1445, 1437, 1438, 1478, 1447, 1439, 1479, 1452, 1458, 1484, 1453,
     1454, 1485, 1460, 1455, 1492, 1461, 1462, 1466, 1494, 1463, 1467, 1495,
     1468, 1508, 1500, 1469, 1470, 1501, 1502, 1471, 1511, 1503, 1711, 1516,
     1522, 1718, 1517, 1518]
  , [     1719, 1524, 1519, 1724, 1525, 1526, 1530, 1726, 1527, 1531, 1727, 1532,
     1759, 1845, 1533, 1534, 1878, 1773, 1535, 1879, 1780, 1775, 1884, 1781,
     1782, 1786, 1886, 1783, 1787, 1887, 1788, 1900, 1906, 1789, 1790, 1902,
     1925, 1791, 1903]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 423,
    maskSum lsU (getMask i) = i + 80 := by decide

theorem M_ok : ∀ i ∈ Finset.range 423,
    maskSum lsU (getMask i) = i + 80 := by
  intro i hi
  have hi' : i < 423 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 80 ≤ n → n ≤ 502 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 80), ?_⟩
  have h := M_ok (n - 80) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 80 ≤ n → n + 80 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 80 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 80 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (80 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base341025
