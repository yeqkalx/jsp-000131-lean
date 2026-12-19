import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 12, 20, 25}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 12, 20, 25}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `381` entries for the `11` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·120 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base37122025

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 12, 20, 25}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 120

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (12, 1), (20, 1),
   (25, 1), (3, 3), (7, 2), (3, 4), (12, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (12, 1), (20, 1),
   (25, 1), (3, 3), (7, 2), (3, 4), (12, 2),
   (3, 5), (7, 3), (20, 2), (25, 2), (3, 6),
   (12, 3), (3, 7), (7, 4), (3, 8), (20, 3),
   (25, 3), (7, 5), (3, 9), (12, 4), (3, 10),
   (7, 6), (20, 4), (3, 11), (12, 5), (25, 4),
   (3, 12), (7, 7), (3, 13), (12, 6), (20, 5),
   (3, 14), (7, 8), (25, 5), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 500 + 120 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     221, 240, 190, 235, 222, 191, 304, 223, 242, 238, 244, 243,
     239, 245, 302, 308, 249, 246, 309, 335, 247, 313, 252, 251,
     342, 253, 390, 316, 315, 254, 317, 396, 255, 368, 318, 363,
     350, 319, 398, 351, 370, 366, 372, 371, 367, 373, 406, 421,
     377, 374, 425, 412, 375, 454, 380, 379, 428, 381, 414, 429,
     465, 382, 434, 430]
  , [     383, 435, 431, 437, 463, 469, 441, 438, 473, 470, 439, 543,
     444, 443, 476, 445, 559, 477, 496, 446, 491, 478, 447, 598,
     479, 498, 494, 500, 499, 495, 501, 605, 624, 505, 502, 606,
     575, 503, 607, 508, 507, 628, 509, 623, 629, 662, 510, 633,
     630, 511, 668, 631, 710, 636, 635, 684, 637, 670, 685, 721,
     638, 690, 686, 639]
  , [     691, 687, 693, 719, 725, 697, 694, 729, 726, 695, 1033, 700,
     699, 732, 701, 1040, 733, 752, 702, 747, 734, 703, 816, 735,
     754, 750, 756, 755, 751, 757, 814, 820, 761, 758, 821, 847,
     759, 825, 764, 763, 854, 765, 902, 828, 827, 766, 829, 908,
     767, 880, 830, 875, 862, 831, 910, 863, 882, 878, 884, 883,
     879, 885, 918, 933]
  , [     889, 886, 937, 924, 887, 966, 892, 891, 940, 893, 926, 941,
     977, 894, 946, 942, 895, 947, 943, 949, 975, 981, 953, 950,
     985, 982, 951, 1149, 956, 955, 988, 957, 1202, 989, 1008, 958,
     1003, 990, 959, 1237, 991, 1010, 1006, 1012, 1011, 1007, 1013, 1211,
     1244, 1017, 1014, 1245, 1264, 1015, 1259, 1020, 1019, 1328, 1021, 1266,
     1262, 1268, 1022, 1263]
  , [     1269, 1023, 1332, 1273, 1270, 1333, 1359, 1271, 1337, 1276, 1275, 1366,
     1277, 1414, 1340, 1339, 1278, 1341, 1420, 1279, 1392, 1342, 1387, 1374,
     1343, 1422, 1375, 1394, 1390, 1396, 1395, 1391, 1397, 1430, 1445, 1401,
     1398, 1449, 1436, 1399, 1478, 1404, 1403, 1452, 1405, 1438, 1453, 1489,
     1406, 1458, 1454, 1407, 1459, 1455, 1461, 1487, 1493, 1465, 1462, 1497,
     1494, 1463, 1567, 1468]
  , [     1467, 1500, 1469, 1583, 1501, 1520, 1470, 1515, 1502, 1471, 1622, 1503,
     1522, 1518, 1524, 1523, 1519, 1525, 1629, 1648, 1529, 1526, 1630, 1599,
     1527, 1631, 1532, 1531, 1652, 1533, 1647, 1653, 1686, 1534, 1657, 1654,
     1535, 1692, 1655, 1734, 1660, 1659, 1708, 1661, 1694, 1709, 1745, 1662,
     1714, 1710, 1663, 1715, 1711, 1717, 1743, 1749, 1721, 1718, 1753, 1750,
     1719]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 381,
    maskSum lsU (getMask i) = i + 120 := by decide

theorem M_ok : ∀ i ∈ Finset.range 381,
    maskSum lsU (getMask i) = i + 120 := by
  intro i hi
  have hi' : i < 381 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 120 ≤ n → n ≤ 500 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 120), ?_⟩
  have h := M_ok (n - 120) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 120 ≤ n → n + 120 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 120 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 120 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (120 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base37122025
