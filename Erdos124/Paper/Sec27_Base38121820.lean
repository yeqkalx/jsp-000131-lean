import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 12, 18, 20}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 12, 18, 20}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `462` entries for the `11` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·84 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38121820

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 12, 18, 20}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 84

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (12, 1), (18, 1),
   (20, 1), (3, 3), (8, 2), (3, 4), (12, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (12, 1), (18, 1),
   (20, 1), (3, 3), (8, 2), (3, 4), (12, 2),
   (3, 5), (18, 2), (20, 2), (8, 3), (3, 6),
   (12, 3), (3, 7), (8, 4), (18, 3), (3, 8),
   (20, 3), (3, 9), (12, 4), (8, 5), (3, 10),
   (18, 4), (20, 4), (3, 11), (12, 5), (8, 6),
   (3, 12), (3, 13), (18, 5), (8, 7), (12, 6),
   (20, 5), (3, 14), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 545 + 84 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     135, 119, 124, 139, 123, 125, 146, 148, 162, 142, 126, 163,
     143, 127, 262, 150, 196, 166, 151, 156, 167, 155, 157, 171,
     173, 208, 178, 158, 204, 174, 159, 205, 175, 185, 212, 182,
     206, 213, 183, 188, 217, 187, 189, 306, 230, 215, 220, 190,
     219, 221, 191, 237, 310, 242, 222, 311, 238, 223, 315, 239,
     249, 358, 246, 348]
  , [     318, 247, 252, 319, 251, 253, 370, 350, 387, 366, 254, 521,
     367, 255, 390, 374, 519, 391, 375, 380, 395, 379, 381, 402,
     404, 418, 398, 382, 419, 399, 383, 534, 406, 452, 422, 407,
     412, 423, 411, 413, 427, 429, 464, 434, 414, 460, 430, 415,
     461, 431, 441, 468, 438, 462, 469, 439, 444, 473, 443, 445,
     614, 486, 471, 476]
  , [     446, 475, 477, 447, 493, 626, 498, 478, 622, 494, 479, 623,
     495, 505, 630, 502, 647, 631, 503, 508, 635, 507, 509, 660,
     674, 654, 638, 510, 655, 639, 511, 662, 708, 678, 663, 668,
     679, 667, 669, 683, 685, 720, 690, 670, 716, 686, 671, 717,
     687, 697, 724, 694, 718, 725, 695, 700, 729, 699, 701, 818,
     742, 727, 732, 702]
  , [     731, 733, 703, 749, 822, 754, 734, 823, 750, 735, 827, 751,
     761, 870, 758, 860, 830, 759, 764, 831, 763, 765, 882, 862,
     899, 878, 766, 1113, 879, 767, 902, 886, 1111, 903, 887, 892,
     907, 891, 893, 914, 916, 930, 910, 894, 931, 911, 895, 1145,
     918, 964, 934, 919, 924, 935, 923, 925, 939, 941, 976, 946,
     926, 972, 942, 927]
  , [     973, 943, 953, 980, 950, 974, 981, 951, 956, 985, 955, 957,
     1232, 998, 983, 988, 958, 987, 989, 959, 1005, 1236, 1010, 990,
     1237, 1006, 991, 1241, 1007, 1017, 1330, 1014, 1239, 1244, 1015, 1020,
     1245, 1019, 1021, 1334, 1266, 1246, 1335, 1022, 1247, 1339, 1023, 1273,
     1382, 1270, 1372, 1342, 1271, 1276, 1343, 1275, 1277, 1394, 1374, 1411,
     1390, 1278, 1545, 1391]
  , [     1279, 1414, 1398, 1543, 1415, 1399, 1404, 1419, 1403, 1405, 1426, 1428,
     1442, 1422, 1406, 1443, 1423, 1407, 1558, 1430, 1476, 1446, 1431, 1436,
     1447, 1435, 1437, 1451, 1453, 1488, 1458, 1438, 1484, 1454, 1439, 1485,
     1455, 1465, 1492, 1462, 1486, 1493, 1463, 1468, 1497, 1467, 1469, 1638,
     1510, 1495, 1500, 1470, 1499, 1501, 1471, 1517, 1650, 1522, 1502, 1646,
     1518, 1503, 1647, 1519]
  , [     1529, 1654, 1526, 1671, 1655, 1527, 1532, 1659, 1531, 1533, 1684, 1698,
     1678, 1662, 1534, 1679, 1663, 1535, 1686, 1732, 1702, 1687, 1692, 1703,
     1691, 1693, 1707, 1709, 1744, 1714, 1694, 1740, 1710, 1695, 1741, 1711,
     1721, 1748, 1718, 1742, 1749, 1719, 1724, 1753, 1723, 1725, 1842, 1766,
     1751, 1756, 1726, 1755, 1757, 1727, 1773, 1846, 1778, 1758, 1847, 1774,
     1759, 1851, 1775, 1785]
  , [     1894, 1782, 1884, 1854, 1783, 1788, 1855, 1787, 1789, 1906, 1886, 1923,
     1902, 1790]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 462,
    maskSum lsU (getMask i) = i + 84 := by decide

theorem M_ok : ∀ i ∈ Finset.range 462,
    maskSum lsU (getMask i) = i + 84 := by
  intro i hi
  have hi' : i < 462 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 84 ≤ n → n ≤ 545 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 84), ?_⟩
  have h := M_ok (n - 84) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 84 ≤ n → n + 84 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 84 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 84 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (84 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base38121820
