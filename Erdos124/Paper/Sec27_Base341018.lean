import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 4, 10, 18}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 4, 10, 18}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `416` entries for the `11` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·80 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base341018

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 4, 10, 18}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 80

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (10, 1), (4, 2),
   (18, 1), (3, 3), (4, 3), (3, 4), (10, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (10, 1), (4, 2),
   (18, 1), (3, 3), (4, 3), (3, 4), (10, 2),
   (3, 5), (4, 4), (18, 2), (3, 6), (10, 3),
   (4, 5), (3, 7), (4, 6), (18, 3), (3, 8),
   (10, 4), (4, 7), (3, 9), (3, 10), (4, 8),
   (10, 5), (18, 4), (3, 11), (4, 9), (3, 12),
   (10, 6), (4, 10), (3, 13), (18, 5), (4, 11),
   (3, 14), (10, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 495 + 80 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     124, 139, 160, 125, 126, 161, 141, 127, 259, 148, 143, 164,
     149, 150, 154, 166, 151, 155, 167, 156, 196, 172, 157, 158,
     173, 174, 159, 180, 175, 224, 181, 182, 186, 205, 183, 187,
     212, 188, 228, 213, 189, 190, 230, 215, 191, 231, 220, 309,
     236, 221, 222, 237, 238, 223, 244, 239, 341, 245, 246, 250,
     343, 247, 251, 348]
  , [     252, 364, 349, 253, 254, 366, 351, 255, 367, 572, 373, 374,
     378, 389, 375, 379, 575, 380, 395, 416, 381, 382, 417, 397,
     383, 607, 404, 399, 420, 405, 406, 410, 422, 407, 411, 423,
     412, 452, 428, 413, 414, 429, 430, 415, 436, 431, 480, 437,
     438, 442, 461, 439, 443, 468, 444, 484, 469, 445, 446, 486,
     471, 447, 487, 476]
  , [     687, 492, 477, 478, 493, 494, 479, 500, 495, 700, 501, 502,
     506, 702, 503, 507, 703, 508, 732, 821, 509, 510, 734, 749,
     511, 735, 756, 751, 853, 757, 758, 762, 855, 759, 763, 860,
     764, 876, 861, 765, 766, 878, 863, 767, 879, 1032, 885, 886,
     890, 901, 887, 891, 1035, 892, 907, 928, 893, 894, 929, 909,
     895, 1039, 916, 911]
  , [     932, 917, 918, 922, 934, 919, 923, 935, 924, 964, 940, 925,
     926, 941, 942, 927, 948, 943, 992, 949, 950, 954, 973, 951,
     955, 980, 956, 996, 981, 957, 958, 998, 983, 959, 999, 988,
     1117, 1004, 989, 990, 1005, 1006, 991, 1012, 1007, 1142, 1013, 1014,
     1018, 1147, 1015, 1019, 1163, 1020, 1149, 1150, 1021, 1022, 1151, 1283,
     1023, 1167, 1188, 1173]
  , [     1174, 1178, 1190, 1175, 1179, 1191, 1180, 1220, 1196, 1181, 1182, 1197,
     1198, 1183, 1204, 1199, 1248, 1205, 1206, 1210, 1229, 1207, 1211, 1236,
     1212, 1252, 1237, 1213, 1214, 1254, 1239, 1215, 1255, 1244, 1333, 1260,
     1245, 1246, 1261, 1262, 1247, 1268, 1263, 1365, 1269, 1270, 1274, 1367,
     1271, 1275, 1372, 1276, 1388, 1373, 1277, 1278, 1390, 1375, 1279, 1391,
     1596, 1397, 1398, 1402]
  , [     1413, 1399, 1403, 1599, 1404, 1419, 1440, 1405, 1406, 1441, 1421, 1407,
     1631, 1428, 1423, 1444, 1429, 1430, 1434, 1446, 1431, 1435, 1447, 1436,
     1476, 1452, 1437, 1438, 1453, 1454, 1439, 1460, 1455, 1504, 1461, 1462,
     1466, 1485, 1463, 1467, 1492, 1468, 1508, 1493, 1469, 1470, 1510, 1495,
     1471, 1511, 1500, 1711, 1516, 1501, 1502, 1517, 1518, 1503, 1524, 1519,
     1724, 1525, 1526, 1530]
  , [     1726, 1527, 1531, 1727, 1532, 1756, 1845, 1533, 1534, 1758, 1773, 1535,
     1759, 1780, 1775, 1877, 1781, 1782, 1786, 1879, 1783, 1787, 1884, 1788,
     1900, 1885, 1789, 1790, 1902, 1887, 1791, 1903]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 416,
    maskSum lsU (getMask i) = i + 80 := by decide

theorem M_ok : ∀ i ∈ Finset.range 416,
    maskSum lsU (getMask i) = i + 80 := by
  intro i hi
  have hi' : i < 416 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 80 ≤ n → n ≤ 495 → ∃ m, maskSum lsU m = n := by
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

/-- A concrete instance: `D = {3, 4, 10, 18}`. -/
def D₁ : Finset ℕ := {3, 4, 10, 18}

theorem sigma_D₁ : ∑ d ∈ D₁, (d - 1 : ℚ)⁻¹ = 307 / 306 := by
  unfold D₁; norm_num

theorem B_D₁ : ∑ d ∈ D₁, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 1531 / 306 := by
  unfold D₁; norm_num

theorem erdos124_D₁ : ∀ᶠ n in atTop, n ∈ ∑ d ∈ D₁, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_contains (D := D₁) (by decide) (by decide) ?_ ?_
  · rw [sigma_D₁]; norm_num
  · rw [B_D₁, sigma_D₁]; norm_num

end Erdos124.Paper.Base341018
