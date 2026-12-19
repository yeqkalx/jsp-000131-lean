import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 7, 22}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 7, 22}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `407` entries for the `11` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·95 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base35722

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 7, 22}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 95

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (7, 1), (3, 2), (22, 1),
   (5, 2), (3, 3), (7, 2), (3, 4), (5, 3),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (7, 1), (3, 2), (22, 1),
   (5, 2), (3, 3), (7, 2), (3, 4), (5, 3),
   (3, 5), (7, 3), (22, 2), (5, 4), (3, 6),
   (3, 7), (7, 4), (5, 5), (3, 8), (22, 3),
   (5, 6), (7, 5), (3, 9), (3, 10), (5, 7),
   (7, 6), (3, 11), (22, 4), (5, 8), (3, 12),
   (7, 7), (3, 13), (5, 9), (3, 14), (22, 5),
   (7, 8), (5, 10), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 501 + 95 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     126, 176, 206, 127, 177, 207, 178, 270, 180, 179, 184, 181,
     216, 182, 227, 186, 183, 188, 187, 220, 189, 231, 190, 235,
     222, 191, 295, 223, 240, 286, 239, 241, 287, 242, 334, 244,
     243, 248, 245, 520, 246, 307, 250, 247, 252, 251, 355, 253,
     311, 254, 315, 348, 255, 359, 318, 363, 350, 319, 545, 351,
     368, 536, 367, 369]
  , [     404, 370, 408, 372, 371, 376, 373, 410, 374, 412, 378, 375,
     380, 379, 414, 381, 561, 382, 432, 462, 383, 433, 463, 434,
     600, 436, 435, 440, 437, 472, 438, 483, 442, 439, 444, 443,
     476, 445, 487, 446, 491, 478, 447, 625, 479, 496, 664, 495,
     497, 632, 498, 666, 500, 499, 504, 501, 636, 502, 670, 506,
     503, 508, 507, 718]
  , [     509, 689, 510, 690, 782, 511, 691, 696, 693, 728, 694, 739,
     698, 695, 700, 699, 732, 701, 743, 702, 747, 734, 703, 807,
     735, 752, 798, 751, 753, 799, 754, 846, 756, 755, 760, 757,
     1036, 758, 819, 762, 759, 764, 763, 867, 765, 823, 766, 827,
     860, 767, 871, 830, 875, 862, 831, 1061, 863, 880, 1052, 879,
     881, 916, 882, 920]
  , [     884, 883, 888, 885, 922, 886, 924, 890, 887, 892, 891, 926,
     893, 1077, 894, 944, 974, 895, 945, 975, 946, 1116, 948, 947,
     952, 949, 984, 950, 995, 954, 951, 956, 955, 988, 957, 999,
     958, 1003, 990, 959, 1141, 991, 1008, 1180, 1007, 1009, 1148, 1010,
     1182, 1012, 1011, 1016, 1013, 1230, 1014, 1201, 1018, 1015, 1020, 1019,
     1203, 1021, 1205, 1022]
  , [     1206, 1251, 1023, 1207, 1212, 1211, 1244, 1213, 1255, 1214, 1259, 1246,
     1215, 1319, 1247, 1264, 1310, 1263, 1265, 1311, 1266, 1358, 1268, 1267,
     1272, 1269, 1544, 1270, 1331, 1274, 1271, 1276, 1275, 1379, 1277, 1335,
     1278, 1339, 1372, 1279, 1383, 1342, 1387, 1374, 1343, 1569, 1375, 1392,
     1560, 1391, 1393, 1428, 1394, 1432, 1396, 1395, 1400, 1397, 1434, 1398,
     1436, 1402, 1399, 1404]
  , [     1403, 1438, 1405, 1585, 1406, 1456, 1486, 1407, 1457, 1487, 1458, 1624,
     1460, 1459, 1464, 1461, 1496, 1462, 1507, 1466, 1463, 1468, 1467, 1500,
     1469, 1511, 1470, 1515, 1502, 1471, 1649, 1503, 1520, 1688, 1519, 1521,
     1656, 1522, 1690, 1524, 1523, 1528, 1525, 1660, 1526, 1694, 1530, 1527,
     1532, 1531, 1742, 1533, 1713, 1534, 1714, 1806, 1535, 1715, 1720, 1717,
     1752, 1718, 1763, 1722]
  , [     1719, 1724, 1723, 1756, 1725, 1767, 1726, 1771, 1758, 1727, 1831, 1759,
     1776, 1822, 1775, 1777, 1823, 1778, 1870, 1780, 1779, 1784, 1781]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 407,
    maskSum lsU (getMask i) = i + 95 := by decide

theorem M_ok : ∀ i ∈ Finset.range 407,
    maskSum lsU (getMask i) = i + 95 := by
  intro i hi
  have hi' : i < 407 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 95 ≤ n → n ≤ 501 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 95), ?_⟩
  have h := M_ok (n - 95) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 95 ≤ n → n + 95 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 95 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 95 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (95 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base35722
