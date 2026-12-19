import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 9, 13, 14, 15}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 9, 13, 14, 15}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `270` entries for the `11` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·174 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base39131415

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 9, 13, 14, 15}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 174

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (13, 1), (14, 1),
   (15, 1), (3, 3), (3, 4), (9, 2), (13, 2),
   (14, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (13, 1), (14, 1),
   (15, 1), (3, 3), (3, 4), (9, 2), (13, 2),
   (14, 2), (15, 2), (3, 5), (3, 6), (9, 3),
   (3, 7), (13, 3), (14, 3), (15, 3), (3, 8),
   (9, 4), (3, 9), (13, 4), (14, 4), (15, 4),
   (3, 10), (9, 5), (3, 11), (13, 5), (3, 12),
   (9, 6), (14, 5), (15, 5), (3, 13), (3, 14),
   (9, 7), (13, 6), (14, 6), (15, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 443 + 174 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     387, 392, 400, 416, 393, 401, 390, 515, 520, 391, 394, 402,
     418, 395, 403, 408, 424, 432, 409, 398, 406, 422, 399, 407,
     410, 426, 434, 411, 427, 435, 440, 457, 465, 414, 430, 438,
     415, 431, 439, 442, 459, 467, 443, 488, 496, 473, 462, 470,
     446, 463, 471, 447, 490, 498, 475, 491, 499, 504, 575, 618,
     478, 494, 502, 479]
  , [     495, 503, 506, 606, 622, 507, 607, 623, 631, 634, 1099, 510,
     635, 1128, 511, 641, 1102, 1110, 638, 1103, 1111, 639, 1130, 1138,
     643, 648, 656, 672, 649, 657, 646, 1134, 1142, 647, 650, 658,
     674, 651, 659, 664, 680, 688, 665, 654, 662, 678, 655, 663,
     666, 682, 690, 667, 683, 691, 696, 713, 721, 670, 686, 694,
     671, 687, 695, 698]
  , [     715, 723, 699, 744, 752, 729, 718, 726, 702, 719, 727, 703,
     746, 754, 731, 747, 755, 760, 1225, 1233, 734, 750, 758, 735,
     751, 759, 762, 1227, 1235, 763, 1256, 1264, 897, 1230, 1238, 766,
     1231, 1239, 767, 1258, 1266, 899, 904, 912, 928, 905, 913, 902,
     1262, 1270, 903, 906, 914, 930, 907, 915, 920, 936, 944, 921,
     910, 918, 934, 911]
  , [     919, 922, 938, 946, 923, 939, 947, 952, 969, 977, 926, 942,
     950, 927, 943, 951, 954, 971, 979, 955, 1000, 1008, 985, 974,
     982, 958, 975, 983, 959, 1002, 1010, 987, 1003, 1011, 1016, 1481,
     1489, 990, 1006, 1014, 991, 1007, 1015, 1018, 1483, 1491, 1019, 1512,
     1520, 1497, 1486, 1494, 1022, 1487, 1495, 1023, 1514, 1522, 1499, 1515,
     1523, 1528, 1599, 1642]
  , [     1502, 1518, 1526, 1503, 1519, 1527, 1530, 1630, 1646, 1531, 1631, 1647,
     1655, 1658]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 270,
    maskSum lsU (getMask i) = i + 174 := by decide

theorem M_ok : ∀ i ∈ Finset.range 270,
    maskSum lsU (getMask i) = i + 174 := by
  intro i hi
  have hi' : i < 270 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 174 ≤ n → n ≤ 443 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 174), ?_⟩
  have h := M_ok (n - 174) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 174 ≤ n → n + 174 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 174 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 174 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (174 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base39131415
