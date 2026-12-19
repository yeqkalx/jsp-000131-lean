import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 4, 12, 26}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 4, 12, 26}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `456` entries for the `11` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·87 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base341226

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 4, 12, 26}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 87

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (12, 1), (4, 2),
   (26, 1), (3, 3), (4, 3), (3, 4), (12, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (12, 1), (4, 2),
   (26, 1), (3, 3), (4, 3), (3, 4), (12, 2),
   (3, 5), (4, 4), (26, 2), (3, 6), (4, 5),
   (12, 3), (3, 7), (4, 6), (3, 8), (4, 7),
   (26, 3), (3, 9), (12, 4), (3, 10), (4, 8),
   (3, 11), (12, 5), (4, 9), (26, 4), (3, 12),
   (4, 10), (3, 13), (12, 6), (4, 11), (3, 14),
   (26, 5), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 542 + 87 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     147, 123, 142, 124, 192, 143, 125, 126, 153, 151, 127, 195,
     155, 196, 156, 165, 166, 157, 158, 167, 199, 159, 171, 178,
     172, 204, 179, 173, 174, 206, 224, 175, 182, 214, 185, 183,
     215, 227, 187, 219, 188, 220, 229, 189, 190, 222, 231, 191,
     223, 235, 242, 236, 311, 243, 237, 238, 347, 316, 239, 246,
     317, 249, 247, 359]
  , [     319, 251, 363, 252, 364, 517, 253, 254, 366, 393, 255, 367,
     374, 395, 377, 375, 531, 403, 379, 398, 380, 448, 399, 381,
     382, 409, 407, 383, 451, 411, 452, 412, 421, 422, 413, 414,
     423, 455, 415, 427, 434, 428, 460, 435, 429, 430, 462, 480,
     431, 438, 470, 441, 439, 471, 483, 443, 475, 444, 476, 485,
     445, 446, 478, 487]
  , [     447, 479, 491, 498, 492, 627, 499, 493, 494, 647, 623, 495,
     502, 633, 505, 503, 659, 635, 507, 636, 508, 655, 637, 509,
     510, 663, 639, 511, 667, 708, 668, 677, 678, 669, 670, 679,
     711, 671, 683, 690, 684, 716, 691, 685, 686, 718, 736, 687,
     694, 726, 697, 695, 727, 739, 699, 731, 700, 732, 741, 701,
     702, 734, 743, 703]
  , [     735, 747, 754, 748, 823, 755, 749, 750, 859, 828, 751, 758,
     829, 761, 759, 871, 831, 763, 875, 764, 876, 1081, 765, 766,
     878, 905, 767, 879, 886, 907, 889, 887, 1118, 915, 891, 910,
     892, 960, 911, 893, 894, 921, 919, 895, 963, 923, 964, 924,
     933, 934, 925, 926, 935, 967, 927, 939, 946, 940, 972, 947,
     941, 942, 974, 992]
  , [     943, 950, 982, 953, 951, 983, 995, 955, 987, 956, 988, 997,
     957, 958, 990, 999, 959, 991, 1003, 1010, 1004, 1209, 1011, 1005,
     1006, 1211, 1243, 1007, 1014, 1253, 1017, 1015, 1246, 1255, 1019, 1247,
     1020, 1266, 1260, 1021, 1022, 1261, 1262, 1023, 1340, 1263, 1270, 1341,
     1273, 1271, 1383, 1343, 1275, 1387, 1276, 1388, 1541, 1277, 1278, 1390,
     1417, 1279, 1391, 1398]
  , [     1419, 1401, 1399, 1555, 1427, 1403, 1422, 1404, 1472, 1423, 1405, 1406,
     1433, 1431, 1407, 1475, 1435, 1476, 1436, 1445, 1446, 1437, 1438, 1447,
     1479, 1439, 1451, 1458, 1452, 1484, 1459, 1453, 1454, 1486, 1504, 1455,
     1462, 1494, 1465, 1463, 1495, 1507, 1467, 1499, 1468, 1500, 1509, 1469,
     1470, 1502, 1511, 1471, 1503, 1515, 1522, 1516, 1651, 1523, 1517, 1518,
     1671, 1647, 1519, 1526]
  , [     1657, 1529, 1527, 1683, 1659, 1531, 1660, 1532, 1679, 1661, 1533, 1534,
     1687, 1663, 1535, 1691, 1732, 1692, 1701, 1702, 1693, 1694, 1703, 1735,
     1695, 1707, 1714, 1708, 1740, 1715, 1709, 1710, 1742, 1760, 1711, 1718,
     1750, 1721, 1719, 1751, 1763, 1723, 1755, 1724, 1756, 1765, 1725, 1726,
     1758, 1767, 1727, 1759, 1771, 1778, 1772, 1847, 1779, 1773, 1774, 1883,
     1852, 1775, 1782, 1853]
  , [     1785, 1783, 1895, 1855, 1787, 1899, 1788, 1900]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 456,
    maskSum lsU (getMask i) = i + 87 := by decide

theorem M_ok : ∀ i ∈ Finset.range 456,
    maskSum lsU (getMask i) = i + 87 := by
  intro i hi
  have hi' : i < 456 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 87 ≤ n → n ≤ 542 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 87), ?_⟩
  have h := M_ok (n - 87) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 87 ≤ n → n + 87 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 87 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 87 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (87 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base341226
