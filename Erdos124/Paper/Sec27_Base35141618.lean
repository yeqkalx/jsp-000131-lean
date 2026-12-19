import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 14, 16, 18}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 14, 16, 18}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `298` entries for the `11` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·111 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base35141618

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 14, 16, 18}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 111

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (14, 1), (16, 1),
   (18, 1), (5, 2), (3, 3), (3, 4), (5, 3),
   (14, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (14, 1), (16, 1),
   (18, 1), (5, 2), (3, 3), (3, 4), (5, 3),
   (14, 2), (3, 5), (16, 2), (18, 2), (5, 4),
   (3, 6), (3, 7), (14, 3), (5, 5), (16, 3),
   (18, 3), (3, 8), (5, 6), (3, 9), (14, 4),
   (3, 10), (16, 4), (5, 7), (18, 4), (3, 11),
   (5, 8), (3, 12), (14, 5), (16, 5), (3, 13),
   (18, 5), (5, 9), (3, 14), (14, 6), (5, 10),
   (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 408 + 111 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     278, 253, 294, 254, 304, 282, 255, 298, 283, 284, 299, 300,
     285, 308, 286, 416, 302, 287, 310, 303, 340, 311, 356, 314,
     420, 342, 315, 316, 343, 368, 317, 432, 318, 347, 348, 319,
     364, 349, 372, 350, 436, 366, 351, 374, 367, 438, 375, 468,
     378, 484, 442, 379, 380, 443, 444, 381, 496, 382, 542, 446,
     383, 476, 447, 492]
  , [     477, 500, 478, 570, 494, 479, 502, 495, 599, 503, 573, 506,
     574, 603, 507, 508, 620, 605, 509, 606, 510, 622, 607, 511,
     623, 694, 631, 724, 634, 740, 698, 635, 636, 699, 700, 637,
     752, 638, 1031, 702, 639, 732, 703, 748, 733, 756, 734, 784,
     750, 735, 758, 751, 786, 759, 780, 762, 788, 781, 763, 764,
     1052, 790, 765, 806]
  , [     766, 816, 794, 767, 810, 795, 796, 811, 812, 797, 820, 798,
     928, 814, 799, 822, 815, 852, 823, 868, 826, 932, 854, 827,
     828, 855, 880, 829, 944, 830, 859, 860, 831, 876, 861, 884,
     862, 948, 878, 863, 886, 879, 950, 887, 980, 890, 996, 954,
     891, 892, 955, 956, 893, 1008, 894, 1262, 958, 895, 988, 959,
     1004, 989, 1012, 990]
  , [     1293, 1006, 991, 1014, 1007, 1277, 1015, 1278, 1018, 1306, 1279, 1019,
     1020, 1308, 1323, 1021, 1309, 1022, 1310, 1440, 1023, 1311, 1334, 1327,
     1364, 1335, 1380, 1338, 1444, 1366, 1339, 1340, 1367, 1392, 1341, 1456,
     1342, 1371, 1372, 1343, 1388, 1373, 1396, 1374, 1460, 1390, 1375, 1398,
     1391, 1462, 1399, 1492, 1402, 1508, 1466, 1403, 1404, 1467, 1468, 1405,
     1520, 1406, 1566, 1470]
  , [     1407, 1500, 1471, 1516, 1501, 1524, 1502, 1594, 1518, 1503, 1526, 1519,
     1623, 1527, 1597, 1530, 1598, 1627, 1531, 1532, 1644, 1629, 1533, 1630,
     1534, 1646, 1631, 1535, 1647, 1718, 1655, 1748, 1658, 1764, 1722, 1659,
     1660, 1723, 1724, 1661, 1776, 1662]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 298,
    maskSum lsU (getMask i) = i + 111 := by decide

theorem M_ok : ∀ i ∈ Finset.range 298,
    maskSum lsU (getMask i) = i + 111 := by
  intro i hi
  have hi' : i < 298 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 111 ≤ n → n ≤ 408 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 111), ?_⟩
  have h := M_ok (n - 111) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 111 ≤ n → n + 111 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 111 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 111 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (111 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base35141618
