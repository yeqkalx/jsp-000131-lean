import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 6, 17}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 6, 17}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `399` entries for the `11` smallest labels of the row; the remaining
`24` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·186 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base45617

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 6, 17}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 186

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (6, 1), (4, 2), (17, 1),
   (5, 2), (6, 2), (4, 3), (5, 3), (6, 3),
   (4, 4)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (6, 1), (4, 2), (17, 1),
   (5, 2), (6, 2), (4, 3), (5, 3), (6, 3),
   (4, 4), (17, 2), (5, 4), (4, 5), (6, 4),
   (5, 5), (4, 6), (17, 3), (6, 5), (5, 6),
   (4, 7), (6, 6), (4, 8), (5, 7), (17, 4),
   (4, 9), (6, 7), (5, 8), (4, 10), (17, 5),
   (6, 8), (5, 9), (4, 11), (5, 10), (6, 9)]

theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide

theorem D₀_nonempty : D₀.Nonempty := by decide

theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ 12 := by decide

theorem bound_Y : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < Y → p.2 < 12 := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ 12 ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)
  have := pow_ge p.1 h1
  unfold labelWeight at h3
  omega

theorem labelsBelow_Y : labelsBelow D₀ 1 Y =
    (D₀ ×ˢ Finset.range 12).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < Y) :=
  labelsBelow_eq_of_range bound_Y (by decide)

theorem labelsBelow_eq : labelsBelow D₀ 1 Y = lsAll.toFinset := by
  rw [labelsBelow_Y]; decide

theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ 1 Y := by
  rw [labelsBelow_eq]; decide

theorem lsU_nodup : lsU.Nodup := by decide

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 584 + 186 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     331, 313, 314, 316, 353, 354, 315, 317, 318, 355, 357, 358,
     319, 346, 348, 359, 360, 347, 349, 350, 361, 362, 364, 351,
     394, 363, 365, 366, 374, 397, 398, 367, 375, 376, 399, 407,
     408, 377, 378, 380, 409, 410, 379, 381, 382, 411, 413, 414,
     383, 426, 428, 415, 524, 427, 429, 430, 438, 526, 534, 431,
     439, 440, 468, 536]
  , [     459, 441, 442, 444, 481, 482, 443, 445, 446, 483, 485, 486,
     447, 474, 476, 487, 488, 475, 477, 478, 489, 490, 492, 479,
     568, 491, 493, 494, 502, 570, 572, 495, 503, 504, 573, 574,
     611, 505, 506, 508, 602, 604, 507, 509, 510, 605, 606, 617,
     511, 620, 607, 650, 619, 621, 622, 630, 653, 654, 623, 631,
     632, 655, 663, 664]
  , [     633, 634, 636, 665, 666, 635, 637, 638, 667, 669, 670, 639,
     682, 684, 671, 1087, 683, 685, 686, 694, 1115, 1117, 687, 695,
     696, 724, 1119, 715, 697, 698, 700, 737, 738, 699, 701, 702,
     739, 741, 742, 703, 730, 732, 743, 744, 731, 733, 734, 745,
     746, 748, 735, 1151, 747, 749, 750, 758, 801, 802, 751, 759,
     760, 803, 805, 806]
  , [     761, 762, 764, 807, 808, 763, 765, 766, 809, 810, 812, 767,
     1251, 811, 813, 814, 822, 1244, 1255, 815, 823, 824, 852, 1257,
     843, 825, 826, 828, 865, 866, 827, 829, 830, 867, 869, 870,
     831, 858, 860, 871, 872, 859, 861, 862, 873, 874, 876, 863,
     906, 875, 877, 878, 886, 909, 910, 879, 887, 888, 911, 919,
     920, 889, 890, 892]
  , [     921, 922, 891, 893, 894, 923, 925, 926, 895, 938, 940, 927,
     1343, 939, 941, 942, 950, 1371, 1373, 943, 951, 952, 980, 1375,
     971, 953, 954, 956, 993, 994, 955, 957, 958, 995, 997, 998,
     959, 986, 988, 999, 1000, 987, 989, 990, 1001, 1002, 1004, 991,
     1407, 1003, 1005, 1006, 1014, 1451, 1453, 1007, 1015, 1016, 1558, 1455,
     1463, 1017, 1018, 1020]
  , [     1483, 1465, 1019, 1021, 1022, 1506, 1467, 1469, 1023, 1507, 1509, 1510,
     1471, 1498, 1500, 1511, 1512, 1499, 1501, 1502, 1513, 1514, 1516, 1503,
     1592, 1515, 1517, 1518, 1526, 1594, 1596, 1519, 1527, 1528, 1597, 1598,
     1635, 1529, 1530, 1532, 1626, 1628, 1531, 1533, 1534, 1629, 1630, 1641,
     1535, 1644, 1631, 1674, 1643, 1645, 1646, 1654, 1677, 1678, 1647, 1655,
     1656, 1679, 1687, 1688]
  , [     1657, 1658, 1660, 1689, 1690, 1659, 1661, 1662, 1691, 1693, 1694, 1663,
     1706, 1708, 1695]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 399,
    maskSum lsU (getMask i) = i + 186 := by decide

theorem M_ok : ∀ i ∈ Finset.range 399,
    maskSum lsU (getMask i) = i + 186 := by
  intro i hi
  have hi' : i < 399 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 186 ≤ n → n ≤ 584 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 186), ?_⟩
  have h := M_ok (n - 186) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 186 ≤ n → n + 186 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 186 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 186 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (186 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base45617
