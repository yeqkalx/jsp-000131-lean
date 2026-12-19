import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 6, 18}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 6, 18}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `364` entries for the `11` smallest labels of the row; the remaining
`24` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·204 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base45618

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 6, 18}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 204

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (6, 1), (4, 2), (18, 1),
   (5, 2), (6, 2), (4, 3), (5, 3), (6, 3),
   (4, 4)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (6, 1), (4, 2), (18, 1),
   (5, 2), (6, 2), (4, 3), (5, 3), (6, 3),
   (4, 4), (18, 2), (5, 4), (4, 5), (6, 4),
   (5, 5), (4, 6), (18, 3), (6, 5), (5, 6),
   (4, 7), (6, 6), (4, 8), (5, 7), (18, 4),
   (4, 9), (6, 7), (5, 8), (4, 10), (6, 8),
   (18, 5), (5, 9), (4, 11), (5, 10), (6, 9)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 567 + 204 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     347, 349, 350, 362, 364, 370, 351, 363, 365, 366, 373, 374,
     398, 367, 406, 375, 376, 514, 407, 408, 377, 378, 380, 409,
     410, 379, 381, 382, 411, 413, 414, 383, 428, 434, 415, 427,
     429, 430, 437, 438, 533, 431, 458, 439, 440, 468, 459, 461,
     441, 442, 444, 482, 463, 443, 445, 446, 485, 486, 554, 447,
     474, 476, 488, 557]
  , [     475, 477, 478, 490, 492, 498, 479, 491, 493, 494, 501, 502,
     570, 495, 610, 503, 504, 573, 574, 613, 505, 506, 508, 602,
     604, 507, 509, 510, 605, 606, 618, 511, 626, 607, 619, 621,
     622, 629, 630, 654, 623, 662, 631, 632, 1071, 663, 664, 633,
     634, 636, 665, 666, 635, 637, 638, 667, 669, 670, 639, 684,
     690, 671, 683, 685]
  , [     686, 693, 694, 1115, 687, 714, 695, 696, 724, 715, 717, 697,
     698, 700, 738, 719, 699, 701, 702, 741, 742, 1175, 703, 730,
     732, 744, 1177, 731, 733, 734, 746, 748, 754, 735, 747, 749,
     750, 757, 758, 802, 751, 1205, 759, 760, 805, 806, 1207, 761,
     762, 764, 808, 836, 763, 765, 766, 810, 812, 818, 767, 811,
     813, 814, 821, 822]
  , [     1244, 815, 842, 823, 824, 852, 843, 845, 825, 826, 828, 866,
     847, 827, 829, 830, 869, 870, 899, 831, 858, 860, 872, 1273,
     859, 861, 862, 874, 876, 882, 863, 875, 877, 878, 885, 886,
     910, 879, 918, 887, 888, 1327, 919, 920, 889, 890, 892, 921,
     922, 891, 893, 894, 923, 925, 926, 895, 940, 946, 927, 939,
     941, 942, 949, 950]
  , [     1371, 943, 970, 951, 952, 980, 971, 973, 953, 954, 956, 994,
     975, 955, 957, 958, 997, 998, 1431, 959, 986, 988, 1000, 1433,
     987, 989, 990, 1002, 1004, 1010, 991, 1003, 1005, 1006, 1013, 1014,
     1453, 1007, 1461, 1015, 1016, 1455, 1482, 1463, 1017, 1018, 1020, 1485,
     1465, 1019, 1021, 1022, 1487, 1467, 1469, 1023, 1509, 1510, 1578, 1471,
     1498, 1500, 1512, 1581]
  , [     1499, 1501, 1502, 1514, 1516, 1522, 1503, 1515, 1517, 1518, 1525, 1526,
     1594, 1519, 1634, 1527, 1528, 1597, 1598, 1637, 1529, 1530, 1532, 1626,
     1628, 1531, 1533, 1534, 1629, 1630, 1642, 1535, 1650, 1631, 1643, 1645,
     1646, 1653, 1654, 1678, 1647, 1686, 1655, 1656]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 364,
    maskSum lsU (getMask i) = i + 204 := by decide

theorem M_ok : ∀ i ∈ Finset.range 364,
    maskSum lsU (getMask i) = i + 204 := by
  intro i hi
  have hi' : i < 364 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 204 ≤ n → n ≤ 567 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 204), ?_⟩
  have h := M_ok (n - 204) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 204 ≤ n → n + 204 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 204 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 204 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (204 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base45618
