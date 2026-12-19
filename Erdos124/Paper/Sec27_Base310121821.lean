import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 10, 12, 18, 21}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 10, 12, 18, 21}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `435` entries for the `11` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·117 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base310121821

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 10, 12, 18, 21}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 117

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (10, 1), (12, 1), (18, 1),
   (21, 1), (3, 3), (3, 4), (10, 2), (12, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (10, 1), (12, 1), (18, 1),
   (21, 1), (3, 3), (3, 4), (10, 2), (12, 2),
   (3, 5), (18, 2), (21, 2), (3, 6), (10, 3),
   (12, 3), (3, 7), (18, 3), (3, 8), (21, 3),
   (10, 4), (3, 9), (12, 4), (3, 10), (10, 5),
   (18, 4), (3, 11), (21, 4), (12, 5), (3, 12),
   (10, 6), (3, 13), (18, 5), (12, 6), (21, 5),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 551 + 117 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     169, 150, 262, 154, 151, 263, 155, 157, 269, 171, 173, 276,
     178, 158, 270, 179, 159, 271, 185, 175, 278, 211, 182, 279,
     186, 183, 285, 187, 189, 301, 218, 215, 286, 219, 190, 287,
     235, 191, 303, 242, 222, 310, 243, 223, 311, 249, 239, 317,
     522, 246, 343, 250, 247, 318, 251, 253, 319, 531, 370, 350,
     537, 254, 351, 553]
  , [     255, 367, 538, 385, 374, 539, 378, 375, 555, 379, 381, 562,
     387, 389, 563, 393, 382, 569, 400, 383, 595, 394, 391, 570,
     395, 397, 571, 402, 404, 602, 403, 398, 603, 409, 399, 619,
     425, 406, 626, 410, 407, 627, 411, 413, 633, 427, 429, 641,
     434, 414, 634, 435, 415, 635, 441, 431, 643, 467, 438, 649,
     442, 439, 656, 443]
  , [     445, 650, 474, 471, 651, 475, 446, 658, 491, 447, 659, 498,
     478, 665, 499, 479, 681, 505, 495, 666, 663, 502, 667, 506,
     503, 683, 507, 509, 690, 670, 782, 691, 671, 510, 697, 687,
     511, 723, 694, 791, 698, 695, 797, 699, 701, 813, 730, 727,
     798, 731, 702, 799, 747, 703, 815, 754, 734, 822, 755, 735,
     823, 761, 751, 829]
  , [     1114, 758, 855, 762, 759, 830, 763, 765, 831, 1138, 882, 862,
     1139, 766, 863, 1145, 767, 879, 1153, 897, 886, 1146, 890, 887,
     1147, 891, 893, 1155, 899, 901, 1161, 905, 894, 1168, 912, 895,
     1162, 906, 903, 1163, 907, 909, 1170, 914, 916, 1171, 915, 910,
     1177, 921, 911, 1193, 937, 918, 1178, 922, 919, 1179, 923, 925,
     1195, 939, 941, 1202]
  , [     946, 926, 1203, 947, 927, 1209, 953, 943, 1235, 979, 950, 1210,
     954, 951, 1211, 955, 957, 1242, 986, 983, 1243, 987, 958, 1259,
     1003, 959, 1266, 1010, 990, 1267, 1011, 991, 1273, 1017, 1007, 1546,
     1270, 1014, 1274, 1018, 1015, 1275, 1019, 1021, 1555, 1394, 1374, 1561,
     1278, 1022, 1577, 1279, 1023, 1562, 1409, 1398, 1563, 1402, 1399, 1579,
     1403, 1405, 1586, 1411]
  , [     1413, 1587, 1417, 1406, 1593, 1424, 1407, 1619, 1418, 1415, 1594, 1419,
     1421, 1595, 1426, 1428, 1626, 1427, 1422, 1627, 1433, 1423, 1643, 1449,
     1430, 1650, 1434, 1431, 1651, 1435, 1437, 1657, 1451, 1453, 1665, 1458,
     1438, 1658, 1459, 1439, 1659, 1465, 1455, 1667, 1491, 1462, 1673, 1466,
     1463, 1680, 1467, 1469, 1674, 1498, 1495, 1675, 1499, 1470, 1682, 1515,
     1471, 1683, 1522, 1502]
  , [     1689, 1523, 1503, 1705, 1529, 1519, 1690, 1687, 1526, 1691, 1530, 1527,
     1707, 1531, 1533, 1714, 1694, 1806, 1715, 1695, 1534, 1721, 1711, 1535,
     1747, 1718, 1815, 1722, 1719, 1821, 1723, 1725, 1837, 1754, 1751, 1822,
     1755, 1726, 1823, 1771, 1727, 1839, 1778, 1758, 1846, 1779, 1759, 1847,
     1785, 1775, 1853]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 435,
    maskSum lsU (getMask i) = i + 117 := by decide

theorem M_ok : ∀ i ∈ Finset.range 435,
    maskSum lsU (getMask i) = i + 117 := by
  intro i hi
  have hi' : i < 435 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 117 ≤ n → n ≤ 551 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 117), ?_⟩
  have h := M_ok (n - 117) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 117 ≤ n → n + 117 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 117 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 117 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (117 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base310121821
