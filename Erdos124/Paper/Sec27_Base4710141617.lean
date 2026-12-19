import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 7, 10, 14, 16, 17}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 7, 10, 14, 16, 17}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `368` entries for the `11` smallest labels of the row; the remaining
`31` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·63 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4710141617

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 7, 10, 14, 16, 17}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 63

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (7, 1), (10, 1), (14, 1), (4, 2),
   (16, 1), (17, 1), (7, 2), (4, 3), (10, 2),
   (14, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (7, 1), (10, 1), (14, 1), (4, 2),
   (16, 1), (17, 1), (7, 2), (4, 3), (10, 2),
   (14, 2), (4, 4), (16, 2), (17, 2), (7, 3),
   (10, 3), (4, 5), (7, 4), (14, 3), (4, 6),
   (16, 3), (17, 3), (10, 4), (4, 7), (7, 5),
   (14, 4), (4, 8), (16, 4), (17, 4), (10, 5),
   (7, 6), (4, 9), (14, 5), (7, 7), (10, 6),
   (4, 10), (16, 5), (17, 5), (4, 11), (7, 8),
   (14, 6), (10, 7)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 430 + 63 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     62, 94, 144, 118, 63, 95, 145, 119, 258, 146, 124, 123,
     148, 147, 125, 261, 149, 126, 176, 150, 153, 127, 177, 151,
     199, 178, 156, 155, 180, 179, 157, 205, 181, 158, 206, 182,
     185, 159, 207, 183, 215, 284, 188, 187, 219, 244, 189, 221,
     286, 190, 222, 313, 246, 191, 223, 343, 247, 316, 315, 252,
     251, 317, 349, 253]
  , [     318, 350, 254, 374, 319, 351, 255, 375, 527, 402, 380, 379,
     404, 403, 381, 564, 405, 382, 432, 406, 409, 383, 433, 407,
     455, 434, 412, 411, 436, 435, 413, 461, 437, 414, 462, 438,
     441, 415, 463, 439, 471, 607, 444, 443, 475, 500, 445, 477,
     660, 446, 478, 773, 502, 447, 479, 662, 503, 639, 689, 508,
     507, 690, 668, 509]
  , [     692, 691, 510, 717, 693, 670, 511, 694, 697, 671, 719, 695,
     727, 796, 700, 699, 731, 756, 701, 733, 798, 702, 734, 825,
     758, 703, 735, 855, 759, 828, 827, 764, 763, 829, 861, 765,
     830, 862, 766, 886, 831, 863, 767, 887, 1074, 914, 892, 891,
     916, 915, 893, 1077, 917, 894, 944, 918, 921, 895, 945, 919,
     967, 946, 924, 923]
  , [     948, 947, 925, 973, 949, 926, 974, 950, 953, 927, 975, 951,
     983, 1170, 956, 955, 987, 1012, 957, 989, 1173, 958, 990, 1174,
     1014, 959, 991, 1175, 1015, 1202, 1180, 1020, 1019, 1203, 1181, 1021,
     1205, 1182, 1022, 1206, 1209, 1183, 1023, 1207, 1239, 1308, 1212, 1211,
     1243, 1268, 1213, 1245, 1310, 1214, 1246, 1337, 1270, 1215, 1247, 1367,
     1271, 1340, 1339, 1276]
  , [     1275, 1341, 1373, 1277, 1342, 1374, 1278, 1398, 1343, 1375, 1279, 1399,
     1551, 1426, 1404, 1403, 1428, 1427, 1405, 1588, 1429, 1406, 1456, 1430,
     1433, 1407, 1457, 1431, 1479, 1458, 1436, 1435, 1460, 1459, 1437, 1485,
     1461, 1438, 1486, 1462, 1465, 1439, 1487, 1463, 1495, 1631, 1468, 1467,
     1499, 1524, 1469, 1501, 1684, 1470, 1502, 1797, 1526, 1471, 1503, 1686,
     1527, 1663, 1713, 1532]
  , [     1531, 1714, 1692, 1533, 1716, 1715, 1534, 1741, 1717, 1694, 1535, 1718,
     1721, 1695, 1743, 1719, 1751, 1820, 1724, 1723, 1755, 1780, 1725, 1757,
     1822, 1726, 1758, 1849, 1782, 1727, 1759, 1879, 1783, 1852, 1851, 1788,
     1787, 1853, 1885, 1789, 1854, 1886, 1790, 1910, 1855, 1887, 1791, 1911]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 368,
    maskSum lsU (getMask i) = i + 63 := by decide

theorem M_ok : ∀ i ∈ Finset.range 368,
    maskSum lsU (getMask i) = i + 63 := by
  intro i hi
  have hi' : i < 368 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 63 ≤ n → n ≤ 430 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 63), ?_⟩
  have h := M_ok (n - 63) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 63 ≤ n → n + 63 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 63 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 63 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (63 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4710141617
