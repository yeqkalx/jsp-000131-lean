import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 6, 9, 10, 15}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 6, 9, 10, 15}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `418` entries for the `11` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·70 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4691015

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 6, 9, 10, 15}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 70

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (9, 1), (10, 1), (15, 1),
   (4, 2), (6, 2), (4, 3), (9, 2), (10, 2),
   (6, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (9, 1), (10, 1), (15, 1),
   (4, 2), (6, 2), (4, 3), (9, 2), (10, 2),
   (6, 3), (15, 2), (4, 4), (9, 3), (10, 3),
   (4, 5), (6, 4), (15, 3), (4, 6), (9, 4),
   (6, 5), (10, 4), (4, 7), (6, 6), (15, 4),
   (9, 5), (4, 8), (10, 5), (4, 9), (6, 7),
   (9, 6), (15, 5), (10, 6), (4, 10), (6, 8),
   (4, 11), (9, 7), (10, 7), (6, 9), (15, 6)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 487 + 70 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     87, 91, 107, 114, 93, 109, 94, 110, 137, 134, 95, 111,
     118, 122, 139, 146, 119, 123, 148, 142, 125, 259, 126, 143,
     150, 154, 127, 266, 151, 155, 171, 178, 157, 173, 158, 174,
     194, 291, 159, 175, 182, 186, 282, 197, 183, 187, 202, 299,
     189, 199, 190, 210, 226, 205, 191, 206, 227, 310, 213, 207,
     214, 218, 234, 330]
  , [     215, 219, 235, 242, 221, 237, 222, 238, 334, 355, 223, 239,
     246, 250, 346, 362, 247, 251, 347, 363, 253, 349, 254, 350,
     366, 393, 255, 351, 367, 374, 378, 395, 402, 375, 379, 404,
     398, 381, 619, 382, 399, 406, 410, 383, 649, 407, 411, 427,
     434, 413, 429, 414, 430, 450, 660, 415, 431, 438, 442, 655,
     453, 439, 443, 458]
  , [     663, 445, 455, 446, 466, 482, 461, 447, 462, 483, 671, 469,
     463, 470, 474, 490, 695, 471, 475, 491, 498, 477, 493, 478,
     494, 717, 703, 479, 495, 502, 506, 719, 726, 503, 507, 842,
     727, 509, 747, 510, 733, 749, 734, 511, 846, 867, 735, 751,
     758, 762, 858, 874, 759, 763, 859, 875, 765, 861, 766, 862,
     878, 905, 767, 863]
  , [     879, 886, 890, 907, 914, 887, 891, 916, 910, 893, 1086, 894,
     911, 918, 922, 895, 1123, 919, 923, 939, 946, 925, 941, 926,
     942, 962, 1131, 927, 943, 950, 954, 1134, 965, 951, 955, 970,
     1142, 957, 967, 958, 978, 994, 973, 959, 974, 995, 1150, 981,
     975, 982, 986, 1002, 1175, 983, 987, 1003, 1010, 989, 1005, 990,
     1006, 1315, 1183, 991]
  , [     1007, 1014, 1018, 1221, 1207, 1015, 1019, 1323, 1213, 1021, 1214, 1022,
     1250, 1229, 1215, 1023, 1251, 1334, 1237, 1231, 1238, 1242, 1258, 1354,
     1239, 1243, 1259, 1266, 1245, 1261, 1246, 1262, 1358, 1379, 1247, 1263,
     1270, 1274, 1370, 1386, 1271, 1275, 1371, 1387, 1277, 1373, 1278, 1374,
     1390, 1417, 1279, 1375, 1391, 1398, 1402, 1419, 1426, 1399, 1403, 1428,
     1422, 1405, 1643, 1406]
  , [     1423, 1430, 1434, 1407, 1673, 1431, 1435, 1451, 1458, 1437, 1453, 1438,
     1454, 1474, 1684, 1439, 1455, 1462, 1466, 1679, 1477, 1463, 1467, 1482,
     1687, 1469, 1479, 1470, 1490, 1506, 1485, 1471, 1486, 1507, 1695, 1493,
     1487, 1494, 1498, 1514, 1719, 1495, 1499, 1515, 1522, 1501, 1517, 1502,
     1518, 1741, 1727, 1503, 1519, 1526, 1530, 1743, 1750, 1527, 1531, 1866,
     1751, 1533, 1771, 1534]
  , [     1757, 1773, 1758, 1535, 1870, 1891, 1759, 1775, 1782, 1786, 1882, 1898,
     1783, 1787, 1883, 1899, 1789, 1885, 1790, 1886, 1902, 1929, 1791, 1887,
     1903, 1910, 1914, 1931, 1938, 1911, 1915, 1940, 1934, 1917]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 418,
    maskSum lsU (getMask i) = i + 70 := by decide

theorem M_ok : ∀ i ∈ Finset.range 418,
    maskSum lsU (getMask i) = i + 70 := by
  intro i hi
  have hi' : i < 418 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 70 ≤ n → n ≤ 487 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 70), ?_⟩
  have h := M_ok (n - 70) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 70 ≤ n → n + 70 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 70 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 70 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (70 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4691015
