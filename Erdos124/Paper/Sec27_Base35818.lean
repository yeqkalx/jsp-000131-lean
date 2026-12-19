import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 8, 18}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 8, 18}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `431` entries for the `11` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·89 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base35818

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 8, 18}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 89

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (8, 1), (3, 2), (18, 1),
   (5, 2), (3, 3), (8, 2), (3, 4), (5, 3),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (8, 1), (3, 2), (18, 1),
   (5, 2), (3, 3), (8, 2), (3, 4), (5, 3),
   (3, 5), (18, 2), (8, 3), (5, 4), (3, 6),
   (3, 7), (5, 5), (8, 4), (18, 3), (3, 8),
   (5, 6), (3, 9), (8, 5), (3, 10), (5, 7),
   (18, 4), (3, 11), (8, 6), (5, 8), (3, 12),
   (3, 13), (18, 5), (5, 9), (8, 7), (3, 14),
   (5, 10), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 519 + 89 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     143, 125, 152, 126, 149, 153, 127, 154, 163, 151, 155, 165,
     169, 157, 170, 158, 167, 171, 159, 203, 173, 177, 174, 178,
     206, 175, 179, 184, 211, 181, 185, 182, 186, 214, 183, 187,
     215, 219, 189, 233, 190, 234, 222, 191, 235, 223, 309, 237,
     241, 238, 242, 311, 239, 243, 248, 317, 245, 249, 246, 250,
     319, 247, 251, 536]
  , [     365, 253, 366, 254, 393, 367, 255, 376, 391, 373, 377, 374,
     378, 401, 375, 379, 587, 399, 381, 408, 382, 405, 409, 383,
     410, 419, 407, 411, 421, 425, 413, 426, 414, 423, 427, 415,
     459, 429, 433, 430, 434, 462, 431, 435, 440, 467, 437, 441,
     438, 442, 470, 439, 443, 471, 475, 445, 489, 446, 490, 478,
     447, 491, 479, 664]
  , [     493, 497, 494, 498, 666, 495, 499, 504, 677, 501, 505, 502,
     506, 679, 503, 507, 715, 685, 509, 686, 510, 718, 687, 511,
     696, 723, 693, 697, 694, 698, 726, 695, 699, 727, 731, 701,
     745, 702, 746, 734, 703, 747, 735, 821, 749, 753, 750, 754,
     823, 751, 755, 760, 829, 757, 761, 758, 762, 831, 759, 763,
     1047, 877, 765, 878]
  , [     766, 905, 879, 767, 888, 903, 885, 889, 886, 890, 913, 887,
     891, 1075, 911, 893, 920, 894, 917, 921, 895, 922, 931, 919,
     923, 933, 937, 925, 938, 926, 935, 939, 927, 971, 941, 945,
     942, 946, 974, 943, 947, 952, 979, 949, 953, 950, 954, 982,
     951, 955, 983, 987, 957, 1001, 958, 1002, 990, 959, 1003, 991,
     1175, 1005, 1009, 1006]
  , [     1010, 1194, 1007, 1011, 1016, 1183, 1013, 1017, 1014, 1018, 1202, 1015,
     1019, 1203, 1208, 1021, 1205, 1022, 1206, 1210, 1023, 1207, 1211, 1239,
     1243, 1213, 1257, 1214, 1258, 1246, 1215, 1259, 1247, 1333, 1261, 1265,
     1262, 1266, 1335, 1263, 1267, 1272, 1341, 1269, 1273, 1270, 1274, 1343,
     1271, 1275, 1560, 1389, 1277, 1390, 1278, 1417, 1391, 1279, 1400, 1415,
     1397, 1401, 1398, 1402]
  , [     1425, 1399, 1403, 1611, 1423, 1405, 1432, 1406, 1429, 1433, 1407, 1434,
     1443, 1431, 1435, 1445, 1449, 1437, 1450, 1438, 1447, 1451, 1439, 1483,
     1453, 1457, 1454, 1458, 1486, 1455, 1459, 1464, 1491, 1461, 1465, 1462,
     1466, 1494, 1463, 1467, 1495, 1499, 1469, 1513, 1470, 1514, 1502, 1471,
     1515, 1503, 1688, 1517, 1521, 1518, 1522, 1690, 1519, 1523, 1528, 1701,
     1525, 1529, 1526, 1530]
  , [     1703, 1527, 1531, 1739, 1709, 1533, 1710, 1534, 1742, 1711, 1535, 1720,
     1747, 1717, 1721, 1718, 1722, 1750, 1719, 1723, 1751, 1755, 1725, 1769,
     1726, 1770, 1758, 1727, 1771, 1759, 1845, 1773, 1777, 1774, 1778, 1847,
     1775, 1779, 1784, 1853, 1781, 1785, 1782, 1786, 1855, 1783, 1787]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 431,
    maskSum lsU (getMask i) = i + 89 := by decide

theorem M_ok : ∀ i ∈ Finset.range 431,
    maskSum lsU (getMask i) = i + 89 := by
  intro i hi
  have hi' : i < 431 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 89 ≤ n → n ≤ 519 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 89), ?_⟩
  have h := M_ok (n - 89) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 89 ≤ n → n + 89 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 89 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 89 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (89 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base35818
