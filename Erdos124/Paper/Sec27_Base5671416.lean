import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {5, 6, 7, 14, 16}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {5, 6, 7, 14, 16}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `364` entries for the `11` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·166 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base5671416

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {5, 6, 7, 14, 16}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 166

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (5, 1), (6, 1), (7, 1), (14, 1), (16, 1),
   (5, 2), (6, 2), (7, 2), (5, 3), (14, 2),
   (6, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (5, 1), (6, 1), (7, 1), (14, 1), (16, 1),
   (5, 2), (6, 2), (7, 2), (5, 3), (14, 2),
   (6, 3), (16, 2), (7, 3), (5, 4), (6, 4),
   (7, 4), (14, 3), (5, 5), (16, 3), (6, 5),
   (5, 6), (7, 5), (14, 4), (6, 6), (16, 4),
   (5, 7), (7, 6), (6, 7), (5, 8), (14, 5),
   (7, 7), (16, 5), (6, 8), (5, 9), (7, 8),
   (14, 6), (5, 10), (6, 9)]

theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide

theorem D₀_nonempty : D₀.Nonempty := by decide

theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ 11 := by decide

theorem bound_Y : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < Y → p.2 < 11 := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ 11 ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)
  have := pow_ge p.1 h1
  unfold labelWeight at h3
  omega

theorem labelsBelow_Y : labelsBelow D₀ 1 Y =
    (D₀ ×ˢ Finset.range 11).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < Y) :=
  labelsBelow_eq_of_range bound_Y (by decide)

theorem labelsBelow_eq : labelsBelow D₀ 1 Y = lsAll.toFinset := by
  rw [labelsBelow_Y]; decide

theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ 1 Y := by
  rw [labelsBelow_eq]; decide

theorem lsU_nodup : lsU.Nodup := by decide

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 529 + 166 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     283, 285, 286, 297, 298, 300, 306, 287, 326, 299, 301, 302,
     309, 310, 312, 330, 303, 338, 311, 313, 314, 316, 334, 341,
     342, 315, 317, 318, 394, 343, 345, 346, 319, 358, 360, 398,
     347, 349, 350, 361, 362, 364, 370, 351, 410, 363, 365, 366,
     373, 374, 376, 414, 367, 426, 375, 377, 378, 380, 427, 429,
     430, 379, 381, 382]
  , [     458, 431, 466, 439, 383, 442, 444, 462, 469, 470, 443, 445,
     446, 562, 471, 473, 474, 447, 486, 488, 566, 475, 477, 478,
     489, 490, 492, 498, 479, 590, 491, 493, 494, 501, 502, 504,
     599, 495, 602, 503, 505, 506, 508, 603, 605, 606, 507, 509,
     510, 626, 607, 666, 619, 511, 622, 629, 630, 632, 670, 623,
     682, 631, 633, 634]
  , [     636, 683, 685, 686, 635, 637, 638, 714, 687, 722, 695, 639,
     698, 700, 718, 725, 726, 699, 701, 702, 1148, 727, 729, 730,
     703, 742, 744, 768, 731, 733, 734, 745, 746, 748, 754, 735,
     1238, 747, 749, 750, 757, 758, 760, 784, 751, 775, 759, 761,
     762, 764, 788, 1257, 779, 763, 765, 766, 790, 792, 802, 783,
     767, 791, 793, 794]
  , [     796, 806, 808, 1273, 795, 797, 798, 809, 810, 812, 818, 799,
     838, 811, 813, 814, 821, 822, 824, 842, 815, 850, 823, 825,
     826, 828, 846, 853, 854, 827, 829, 830, 906, 855, 857, 858,
     831, 870, 872, 910, 859, 861, 862, 873, 874, 876, 882, 863,
     922, 875, 877, 878, 885, 886, 888, 926, 879, 938, 887, 889,
     890, 892, 939, 941]
  , [     942, 891, 893, 894, 970, 943, 978, 951, 895, 954, 956, 974,
     981, 982, 955, 957, 958, 1404, 983, 985, 986, 959, 998, 1000,
     1482, 987, 989, 990, 1001, 1002, 1004, 1010, 991, 1494, 1003, 1005,
     1006, 1013, 1014, 1016, 1498, 1007, 1510, 1015, 1017, 1018, 1020, 1502,
     1513, 1514, 1019, 1021, 1022, 1614, 1515, 1517, 1518, 1023, 1526, 1528,
     1623, 1519, 1626, 1527]
  , [     1529, 1530, 1532, 1627, 1629, 1630, 1531, 1533, 1534, 1650, 1631, 1690,
     1643, 1535, 1646, 1653, 1654, 1656, 1694, 1647, 1706, 1655, 1657, 1658,
     1660, 1707, 1709, 1710, 1659, 1661, 1662, 1738, 1711, 1746, 1719, 1663,
     1722, 1724, 1742, 1749, 1750, 1723, 1725, 1726]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 364,
    maskSum lsU (getMask i) = i + 166 := by decide

theorem M_ok : ∀ i ∈ Finset.range 364,
    maskSum lsU (getMask i) = i + 166 := by
  intro i hi
  have hi' : i < 364 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 166 ≤ n → n ≤ 529 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 166), ?_⟩
  have h := M_ok (n - 166) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 166 ≤ n → n + 166 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 166 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 166 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (166 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base5671416
