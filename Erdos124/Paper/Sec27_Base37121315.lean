import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 12, 13, 15}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 12, 13, 15}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `246` entries for the `11` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·142 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base37121315

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 12, 13, 15}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 142

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (12, 1), (13, 1),
   (15, 1), (3, 3), (7, 2), (3, 4), (12, 2),
   (13, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (12, 1), (13, 1),
   (15, 1), (3, 3), (7, 2), (3, 4), (12, 2),
   (13, 2), (15, 2), (3, 5), (7, 3), (3, 6),
   (12, 3), (3, 7), (13, 3), (7, 4), (15, 3),
   (3, 8), (7, 5), (3, 9), (12, 4), (13, 4),
   (15, 4), (3, 10), (7, 6), (3, 11), (12, 5),
   (13, 5), (3, 12), (15, 5), (7, 7), (3, 13),
   (12, 6), (3, 14), (13, 6), (7, 8), (15, 6),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 387 + 142 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     348, 347, 364, 349, 371, 365, 373, 350, 402, 366, 351, 403,
     367, 375, 517, 380, 379, 406, 381, 399, 407, 519, 382, 411,
     428, 383, 435, 429, 437, 414, 457, 430, 415, 481, 431, 439,
     460, 444, 443, 461, 445, 557, 485, 462, 446, 489, 463, 447,
     559, 476, 475, 492, 477, 499, 493, 501, 478, 590, 494, 479,
     591, 495, 503, 604]
  , [     508, 507, 605, 509, 621, 629, 606, 510, 622, 607, 511, 623,
     631, 1083, 636, 635, 662, 637, 655, 663, 1129, 638, 667, 684,
     639, 691, 685, 693, 670, 713, 686, 671, 737, 687, 695, 716,
     700, 699, 717, 701, 780, 741, 718, 702, 745, 719, 703, 782,
     732, 731, 748, 733, 755, 749, 757, 734, 797, 750, 735, 821,
     751, 759, 814, 764]
  , [     763, 815, 765, 844, 828, 827, 766, 829, 1294, 767, 846, 830,
     873, 847, 831, 1269, 860, 859, 876, 861, 883, 877, 885, 862,
     914, 878, 863, 915, 879, 887, 1339, 892, 891, 918, 893, 911,
     919, 1385, 894, 923, 940, 895, 947, 941, 949, 926, 969, 942,
     927, 993, 943, 951, 972, 956, 955, 973, 957, 1403, 997, 974,
     958, 1001, 975, 959]
  , [     1435, 988, 987, 1004, 989, 1011, 1005, 1013, 990, 1439, 1006, 991,
     1463, 1007, 1015, 1467, 1020, 1019, 1581, 1021, 1486, 1470, 1513, 1022,
     1471, 1583, 1023, 1499, 1516, 1501, 1523, 1517, 1525, 1502, 1614, 1518,
     1503, 1615, 1519, 1527, 1628, 1532, 1531, 1629, 1533, 1645, 1653, 1630,
     1534, 1646, 1631, 1535, 1647, 1655]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 246,
    maskSum lsU (getMask i) = i + 142 := by decide

theorem M_ok : ∀ i ∈ Finset.range 246,
    maskSum lsU (getMask i) = i + 142 := by
  intro i hi
  have hi' : i < 246 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 142 ≤ n → n ≤ 387 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 142), ?_⟩
  have h := M_ok (n - 142) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 142 ≤ n → n + 142 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 142 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 142 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (142 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base37121315
