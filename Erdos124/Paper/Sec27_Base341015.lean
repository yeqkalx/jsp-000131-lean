import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 4, 10, 15}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 4, 10, 15}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `427` entries for the `11` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·64 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base341015

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 4, 10, 15}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 64

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (10, 1), (15, 1),
   (4, 2), (3, 3), (4, 3), (3, 4), (10, 2),
   (15, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (10, 1), (15, 1),
   (4, 2), (3, 3), (4, 3), (3, 4), (10, 2),
   (15, 2), (3, 5), (4, 4), (3, 6), (10, 3),
   (4, 5), (3, 7), (15, 3), (4, 6), (3, 8),
   (10, 4), (4, 7), (3, 9), (15, 4), (3, 10),
   (4, 8), (10, 5), (3, 11), (4, 9), (3, 12),
   (15, 5), (10, 6), (4, 10), (3, 13), (4, 11),
   (3, 14), (10, 7), (15, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 490 + 64 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     93, 94, 110, 116, 95, 111, 117, 118, 122, 132, 119, 123,
     133, 124, 138, 144, 125, 126, 145, 140, 127, 258, 141, 142,
     148, 152, 143, 149, 150, 154, 170, 151, 155, 171, 156, 172,
     196, 157, 158, 174, 180, 159, 175, 181, 182, 186, 204, 183,
     187, 205, 188, 212, 216, 189, 190, 214, 218, 191, 215, 219,
     235, 220, 236, 332]
  , [     221, 222, 238, 244, 223, 239, 245, 246, 250, 346, 247, 251,
     347, 252, 348, 364, 253, 254, 350, 366, 255, 351, 367, 373,
     374, 378, 388, 375, 379, 389, 380, 394, 400, 381, 382, 401,
     396, 383, 622, 397, 398, 404, 408, 399, 405, 406, 410, 426,
     407, 411, 427, 412, 428, 452, 413, 414, 430, 436, 415, 431,
     437, 438, 442, 460]
  , [     439, 443, 461, 444, 468, 472, 445, 446, 470, 474, 447, 471,
     475, 491, 476, 492, 694, 477, 478, 494, 500, 479, 495, 501,
     502, 506, 702, 503, 507, 703, 508, 731, 747, 509, 510, 844,
     733, 511, 750, 756, 735, 751, 757, 758, 762, 858, 759, 763,
     859, 764, 860, 876, 765, 766, 862, 878, 767, 863, 879, 885,
     886, 890, 900, 887]
  , [     891, 901, 892, 906, 912, 893, 894, 913, 908, 895, 1055, 909,
     910, 916, 920, 911, 917, 918, 922, 938, 919, 923, 939, 924,
     940, 964, 925, 926, 942, 948, 927, 943, 949, 950, 954, 972,
     951, 955, 973, 956, 980, 984, 957, 958, 982, 986, 959, 983,
     987, 1003, 988, 1004, 1164, 989, 990, 1006, 1012, 991, 1007, 1013,
     1014, 1018, 1178, 1015]
  , [     1019, 1179, 1020, 1180, 1196, 1021, 1022, 1182, 1198, 1023, 1183, 1199,
     1205, 1206, 1210, 1228, 1207, 1211, 1229, 1212, 1236, 1240, 1213, 1214,
     1238, 1242, 1215, 1239, 1243, 1259, 1244, 1260, 1356, 1245, 1246, 1262,
     1268, 1247, 1263, 1269, 1270, 1274, 1370, 1271, 1275, 1371, 1276, 1372,
     1388, 1277, 1278, 1374, 1390, 1279, 1375, 1391, 1397, 1398, 1402, 1412,
     1399, 1403, 1413, 1404]
  , [     1418, 1424, 1405, 1406, 1425, 1420, 1407, 1646, 1421, 1422, 1428, 1432,
     1423, 1429, 1430, 1434, 1450, 1431, 1435, 1451, 1436, 1452, 1476, 1437,
     1438, 1454, 1460, 1439, 1455, 1461, 1462, 1466, 1484, 1463, 1467, 1485,
     1468, 1492, 1496, 1469, 1470, 1494, 1498, 1471, 1495, 1499, 1515, 1500,
     1516, 1718, 1501, 1502, 1518, 1524, 1503, 1519, 1525, 1526, 1530, 1726,
     1527, 1531, 1727, 1532]
  , [     1755, 1771, 1533, 1534, 1868, 1757, 1535, 1774, 1780, 1759, 1775, 1781,
     1782, 1786, 1882, 1783, 1787, 1883, 1788, 1884, 1900, 1789, 1790, 1886,
     1902, 1791, 1887, 1903, 1909, 1910, 1914, 1924, 1911, 1915, 1925, 1916,
     1930, 1936, 1917, 1918, 1937, 1932, 1919]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 427,
    maskSum lsU (getMask i) = i + 64 := by decide

theorem M_ok : ∀ i ∈ Finset.range 427,
    maskSum lsU (getMask i) = i + 64 := by
  intro i hi
  have hi' : i < 427 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 64 ≤ n → n ≤ 490 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 64), ?_⟩
  have h := M_ok (n - 64) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 64 ≤ n → n + 64 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 64 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 64 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (64 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

/-- A concrete instance: `D = {3, 4, 10, 15}`. -/
def D₁ : Finset ℕ := {3, 4, 10, 15}

theorem sigma_D₁ : ∑ d ∈ D₁, (d - 1 : ℚ)⁻¹ = 64 / 63 := by
  unfold D₁; norm_num

theorem B_D₁ : ∑ d ∈ D₁, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 316 / 63 := by
  unfold D₁; norm_num

theorem erdos124_D₁ : ∀ᶠ n in atTop, n ∈ ∑ d ∈ D₁, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_contains (D := D₁) (by decide) (by decide) ?_ ?_
  · rw [sigma_D₁]; norm_num
  · rw [B_D₁, sigma_D₁]; norm_num

end Erdos124.Paper.Base341015
