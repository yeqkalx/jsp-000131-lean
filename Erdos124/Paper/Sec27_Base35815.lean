import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 8, 15}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 8, 15}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `416` entries for the `11` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·86 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base35815

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 8, 15}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 86

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (8, 1), (3, 2), (15, 1),
   (5, 2), (3, 3), (8, 2), (3, 4), (5, 3),
   (15, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (8, 1), (3, 2), (15, 1),
   (5, 2), (3, 3), (8, 2), (3, 4), (5, 3),
   (15, 2), (3, 5), (8, 3), (5, 4), (3, 6),
   (3, 7), (5, 5), (15, 3), (8, 4), (3, 8),
   (5, 6), (3, 9), (8, 5), (15, 4), (3, 10),
   (5, 7), (3, 11), (8, 6), (5, 8), (3, 12),
   (15, 5), (3, 13), (5, 9), (8, 7), (3, 14),
   (5, 10), (15, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 501 + 86 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     142, 125, 152, 126, 149, 153, 127, 154, 162, 151, 155, 163,
     168, 157, 165, 158, 166, 170, 159, 167, 171, 177, 203, 173,
     282, 174, 179, 184, 175, 181, 185, 182, 186, 214, 183, 187,
     215, 219, 189, 232, 190, 229, 222, 191, 234, 223, 231, 235,
     241, 314, 237, 311, 238, 243, 248, 239, 245, 249, 246, 250,
     319, 247, 251, 359]
  , [     363, 253, 537, 254, 392, 366, 255, 376, 367, 373, 377, 374,
     378, 401, 375, 379, 551, 398, 381, 408, 382, 405, 409, 383,
     410, 418, 407, 411, 419, 424, 413, 421, 414, 422, 426, 415,
     423, 427, 433, 459, 429, 618, 430, 435, 440, 431, 437, 441,
     438, 442, 470, 439, 443, 471, 475, 445, 488, 446, 485, 478,
     447, 490, 479, 487]
  , [     491, 497, 665, 493, 666, 494, 499, 504, 495, 501, 505, 502,
     506, 678, 503, 507, 679, 683, 509, 715, 510, 794, 686, 511,
     696, 687, 693, 697, 694, 698, 726, 695, 699, 727, 731, 701,
     744, 702, 741, 734, 703, 746, 735, 743, 747, 753, 826, 749,
     823, 750, 755, 760, 751, 757, 761, 758, 762, 831, 759, 763,
     871, 875, 765, 1081]
  , [     766, 904, 878, 767, 888, 879, 885, 889, 886, 890, 913, 887,
     891, 1130, 910, 893, 920, 894, 917, 921, 895, 922, 930, 919,
     923, 931, 936, 925, 933, 926, 934, 938, 927, 935, 939, 945,
     971, 941, 1177, 942, 947, 952, 943, 949, 953, 950, 954, 982,
     951, 955, 983, 987, 957, 1000, 958, 997, 990, 959, 1002, 991,
     999, 1003, 1009, 1209]
  , [     1005, 1210, 1006, 1011, 1016, 1007, 1013, 1017, 1014, 1018, 1253, 1015,
     1019, 1258, 1247, 1021, 1259, 1022, 1338, 1261, 1023, 1262, 1267, 1272,
     1263, 1269, 1273, 1270, 1274, 1343, 1271, 1275, 1383, 1387, 1277, 1561,
     1278, 1416, 1390, 1279, 1400, 1391, 1397, 1401, 1398, 1402, 1425, 1399,
     1403, 1575, 1422, 1405, 1432, 1406, 1429, 1433, 1407, 1434, 1442, 1431,
     1435, 1443, 1448, 1437]
  , [     1445, 1438, 1446, 1450, 1439, 1447, 1451, 1457, 1483, 1453, 1642, 1454,
     1459, 1464, 1455, 1461, 1465, 1462, 1466, 1494, 1463, 1467, 1495, 1499,
     1469, 1512, 1470, 1509, 1502, 1471, 1514, 1503, 1511, 1515, 1521, 1689,
     1517, 1690, 1518, 1523, 1528, 1519, 1525, 1529, 1526, 1530, 1702, 1527,
     1531, 1703, 1707, 1533, 1739, 1534, 1818, 1710, 1535, 1720, 1711, 1717,
     1721, 1718, 1722, 1750]
  , [     1719, 1723, 1751, 1755, 1725, 1768, 1726, 1765, 1758, 1727, 1770, 1759,
     1767, 1771, 1777, 1850, 1773, 1847, 1774, 1779, 1784, 1775, 1781, 1785,
     1782, 1786, 1855, 1783, 1787, 1895, 1899, 1789]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 416,
    maskSum lsU (getMask i) = i + 86 := by decide

theorem M_ok : ∀ i ∈ Finset.range 416,
    maskSum lsU (getMask i) = i + 86 := by
  intro i hi
  have hi' : i < 416 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 86 ≤ n → n ≤ 501 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 86), ?_⟩
  have h := M_ok (n - 86) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 86 ≤ n → n + 86 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 86 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 86 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (86 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base35815
