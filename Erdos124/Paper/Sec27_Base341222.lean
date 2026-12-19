import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 4, 12, 22}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 4, 12, 22}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `460` entries for the `11` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·83 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base341222

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 4, 12, 22}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 83

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (12, 1), (4, 2),
   (22, 1), (3, 3), (4, 3), (3, 4), (12, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (12, 1), (4, 2),
   (22, 1), (3, 3), (4, 3), (3, 4), (12, 2),
   (3, 5), (4, 4), (22, 2), (3, 6), (4, 5),
   (12, 3), (3, 7), (4, 6), (3, 8), (22, 3),
   (4, 7), (3, 9), (12, 4), (3, 10), (4, 8),
   (3, 11), (22, 4), (12, 5), (4, 9), (3, 12),
   (4, 10), (3, 13), (12, 6), (4, 11), (3, 14),
   (22, 5), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 542 + 83 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     139, 123, 140, 124, 147, 141, 125, 126, 192, 143, 127, 193,
     153, 151, 263, 165, 155, 196, 156, 167, 197, 157, 158, 178,
     172, 159, 179, 173, 174, 204, 224, 175, 182, 206, 185, 183,
     207, 214, 187, 217, 188, 300, 229, 189, 190, 220, 231, 191,
     221, 222, 242, 236, 223, 243, 237, 238, 345, 316, 239, 246,
     317, 249, 247, 359]
  , [     319, 251, 350, 252, 364, 351, 253, 254, 366, 517, 255, 367,
     374, 393, 377, 375, 523, 395, 379, 396, 380, 403, 397, 381,
     382, 448, 399, 383, 449, 409, 407, 549, 421, 411, 452, 412,
     423, 453, 413, 414, 434, 428, 415, 435, 429, 430, 460, 480,
     431, 438, 462, 441, 439, 463, 470, 443, 473, 444, 613, 485,
     445, 446, 476, 487]
  , [     447, 477, 478, 498, 492, 479, 499, 493, 494, 645, 623, 495,
     502, 633, 505, 503, 651, 635, 507, 636, 508, 653, 637, 509,
     510, 655, 639, 511, 665, 663, 775, 677, 667, 708, 668, 679,
     709, 669, 670, 690, 684, 671, 691, 685, 686, 716, 736, 687,
     694, 718, 697, 695, 719, 726, 699, 729, 700, 812, 741, 701,
     702, 732, 743, 703]
  , [     733, 734, 754, 748, 735, 755, 749, 750, 857, 828, 751, 758,
     829, 761, 759, 871, 831, 763, 862, 764, 876, 863, 765, 766,
     878, 1083, 767, 879, 886, 905, 889, 887, 1116, 907, 891, 908,
     892, 915, 909, 893, 894, 960, 911, 895, 961, 921, 919, 1161,
     933, 923, 964, 924, 935, 965, 925, 926, 946, 940, 927, 947,
     941, 942, 972, 992]
  , [     943, 950, 974, 953, 951, 975, 982, 955, 985, 956, 1202, 997,
     957, 958, 988, 999, 959, 989, 990, 1010, 1004, 991, 1011, 1005,
     1006, 1211, 1241, 1007, 1014, 1253, 1017, 1015, 1244, 1255, 1019, 1245,
     1020, 1266, 1260, 1021, 1022, 1261, 1262, 1023, 1340, 1263, 1270, 1341,
     1273, 1271, 1383, 1343, 1275, 1374, 1276, 1388, 1375, 1277, 1278, 1390,
     1541, 1279, 1391, 1398]
  , [     1417, 1401, 1399, 1547, 1419, 1403, 1420, 1404, 1427, 1421, 1405, 1406,
     1472, 1423, 1407, 1473, 1433, 1431, 1573, 1445, 1435, 1476, 1436, 1447,
     1477, 1437, 1438, 1458, 1452, 1439, 1459, 1453, 1454, 1484, 1504, 1455,
     1462, 1486, 1465, 1463, 1487, 1494, 1467, 1497, 1468, 1637, 1509, 1469,
     1470, 1500, 1511, 1471, 1501, 1502, 1522, 1516, 1503, 1523, 1517, 1518,
     1669, 1647, 1519, 1526]
  , [     1657, 1529, 1527, 1675, 1659, 1531, 1660, 1532, 1677, 1661, 1533, 1534,
     1679, 1663, 1535, 1689, 1687, 1799, 1701, 1691, 1732, 1692, 1703, 1733,
     1693, 1694, 1714, 1708, 1695, 1715, 1709, 1710, 1740, 1760, 1711, 1718,
     1742, 1721, 1719, 1743, 1750, 1723, 1753, 1724, 1836, 1765, 1725, 1726,
     1756, 1767, 1727, 1757, 1758, 1778, 1772, 1759, 1779, 1773, 1774, 1881,
     1852, 1775, 1782, 1853]
  , [     1785, 1783, 1895, 1855, 1787, 1886, 1788, 1900, 1887, 1789, 1790, 1902]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 460,
    maskSum lsU (getMask i) = i + 83 := by decide

theorem M_ok : ∀ i ∈ Finset.range 460,
    maskSum lsU (getMask i) = i + 83 := by
  intro i hi
  have hi' : i < 460 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 83 ≤ n → n ≤ 542 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 83), ?_⟩
  have h := M_ok (n - 83) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 83 ≤ n → n + 83 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 83 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 83 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (83 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base341222
