import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 11, 16, 18, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 11, 16, 18, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `347` entries for the `11` smallest labels of the row; the remaining
`25` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·229 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base311161819

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 11, 16, 18, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 229

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (11, 1), (16, 1), (18, 1),
   (19, 1), (3, 3), (3, 4), (11, 2), (3, 5),
   (16, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (11, 1), (16, 1), (18, 1),
   (19, 1), (3, 3), (3, 4), (11, 2), (3, 5),
   (16, 2), (18, 2), (19, 2), (3, 6), (11, 3),
   (3, 7), (16, 3), (18, 3), (3, 8), (19, 3),
   (11, 4), (3, 9), (3, 10), (16, 4), (18, 4),
   (19, 4), (11, 5), (3, 11), (3, 12), (16, 5),
   (3, 13), (11, 6), (18, 5), (19, 5), (3, 14),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 575 + 229 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     396, 395, 404, 397, 419, 405, 421, 408, 424, 398, 409, 406,
     399, 433, 407, 423, 410, 426, 412, 411, 427, 413, 429, 455,
     437, 458, 440, 414, 430, 441, 415, 431, 469, 439, 472, 442,
     462, 444, 443, 463, 445, 471, 487, 474, 490, 476, 446, 491,
     477, 447, 526, 501, 534, 504, 478, 494, 505, 479, 495, 540,
     503, 555, 506, 557]
  , [     508, 507, 586, 509, 542, 558, 569, 543, 559, 510, 567, 600,
     511, 590, 572, 571, 591, 573, 599, 615, 602, 618, 604, 574,
     619, 605, 575, 1084, 629, 1103, 632, 606, 622, 633, 607, 623,
     1086, 631, 1117, 634, 642, 636, 635, 643, 637, 645, 1145, 648,
     1135, 656, 638, 646, 657, 639, 647, 1147, 650, 1149, 652, 651,
     660, 653, 675, 661]
  , [     677, 664, 680, 654, 665, 662, 655, 689, 663, 679, 666, 682,
     668, 667, 683, 669, 685, 711, 693, 714, 696, 670, 686, 697,
     671, 687, 725, 695, 728, 698, 718, 700, 699, 719, 701, 727,
     743, 730, 746, 732, 702, 747, 733, 703, 793, 757, 783, 760,
     734, 750, 761, 735, 751, 795, 759, 797, 762, 839, 764, 763,
     824, 765, 814, 825]
  , [     799, 815, 853, 766, 856, 826, 767, 828, 827, 847, 829, 855,
     871, 858, 874, 860, 830, 875, 861, 831, 1340, 885, 1359, 888,
     862, 878, 889, 863, 879, 1342, 887, 1373, 890, 898, 892, 891,
     899, 893, 901, 1401, 904, 1391, 912, 894, 902, 913, 895, 903,
     1403, 906, 1405, 908, 907, 916, 909, 931, 917, 933, 920, 936,
     910, 921, 918, 911]
  , [     945, 919, 935, 922, 938, 924, 923, 939, 925, 941, 967, 949,
     970, 952, 926, 942, 953, 927, 943, 981, 951, 984, 954, 974,
     956, 955, 975, 957, 983, 999, 986, 1002, 988, 958, 1003, 989,
     959, 1468, 1013, 1487, 1016, 990, 1006, 1017, 991, 1007, 1470, 1015,
     1501, 1018, 1550, 1020, 1019, 1528, 1021, 1518, 1529, 1503, 1519, 1564,
     1022, 1579, 1530, 1023]
  , [     1532, 1531, 1610, 1533, 1566, 1582, 1593, 1567, 1583, 1534, 1591, 1624,
     1535, 1614, 1596, 1595, 1615, 1597, 1623, 1639, 1626, 1642, 1628, 1598,
     1643, 1629, 1599]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 347,
    maskSum lsU (getMask i) = i + 229 := by decide

theorem M_ok : ∀ i ∈ Finset.range 347,
    maskSum lsU (getMask i) = i + 229 := by
  intro i hi
  have hi' : i < 347 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 229 ≤ n → n ≤ 575 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 229), ?_⟩
  have h := M_ok (n - 229) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 229 ≤ n → n + 229 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 229 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 229 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (229 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base311161819
