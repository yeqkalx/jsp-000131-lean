import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 7, 9, 14, 15}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 7, 9, 14, 15}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `271` entries for the `11` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·205 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4791415

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 7, 9, 14, 15}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 205

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (7, 1), (9, 1), (14, 1), (15, 1),
   (4, 2), (7, 2), (4, 3), (9, 2), (14, 2),
   (15, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (7, 1), (9, 1), (14, 1), (15, 1),
   (4, 2), (7, 2), (4, 3), (9, 2), (14, 2),
   (15, 2), (4, 4), (7, 3), (9, 3), (4, 5),
   (7, 4), (14, 3), (15, 3), (4, 6), (9, 4),
   (4, 7), (7, 5), (14, 4), (15, 4), (9, 5),
   (4, 8), (7, 6), (4, 9), (9, 6), (14, 5),
   (15, 5), (7, 7), (4, 10), (4, 11), (9, 7),
   (7, 8), (14, 6), (15, 6)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 475 + 205 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     451, 446, 453, 456, 464, 447, 528, 457, 465, 455, 458, 466,
     460, 468, 459, 467, 461, 469, 472, 462, 470, 486, 473, 463,
     471, 474, 490, 476, 492, 475, 491, 477, 493, 501, 478, 494,
     502, 558, 479, 495, 503, 506, 567, 508, 577, 507, 1043, 509,
     1045, 573, 510, 579, 574, 581, 511, 592, 575, 1066, 585, 593,
     583, 586, 594, 588]
  , [     596, 587, 595, 589, 597, 600, 590, 598, 614, 601, 591, 599,
     602, 618, 604, 620, 603, 619, 605, 621, 629, 606, 622, 630,
     665, 607, 623, 631, 634, 668, 636, 667, 635, 669, 637, 693,
     670, 638, 694, 790, 671, 639, 695, 698, 705, 700, 796, 699,
     795, 701, 797, 707, 702, 709, 712, 720, 703, 799, 713, 721,
     711, 714, 722, 716]
  , [     724, 715, 723, 717, 725, 728, 718, 726, 742, 729, 719, 727,
     730, 746, 732, 748, 731, 747, 733, 749, 757, 734, 750, 758,
     854, 735, 751, 759, 762, 858, 764, 860, 763, 859, 765, 861,
     877, 766, 862, 878, 886, 767, 863, 879, 887, 890, 924, 892,
     923, 891, 925, 893, 949, 926, 894, 950, 1271, 927, 895, 951,
     954, 961, 956, 1277]
  , [     955, 1389, 957, 1374, 963, 958, 965, 968, 976, 959, 1402, 969,
     977, 967, 970, 978, 972, 980, 971, 979, 973, 981, 984, 974,
     982, 998, 985, 975, 983, 986, 1002, 988, 1004, 987, 1003, 989,
     1005, 1013, 990, 1006, 1014, 1489, 991, 1007, 1015, 1018, 1492, 1020,
     1491, 1019, 1493, 1021, 1486, 1494, 1022, 1497, 1487, 1495, 1023, 1514,
     1500, 1516, 1499, 1515]
  , [     1501, 1517, 1525, 1502, 1518, 1526, 1582, 1503, 1519, 1527, 1530, 1591,
     1532, 1601, 1531]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 271,
    maskSum lsU (getMask i) = i + 205 := by decide

theorem M_ok : ∀ i ∈ Finset.range 271,
    maskSum lsU (getMask i) = i + 205 := by
  intro i hi
  have hi' : i < 271 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 205 ≤ n → n ≤ 475 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 205), ?_⟩
  have h := M_ok (n - 205) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 205 ≤ n → n + 205 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 205 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 205 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (205 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4791415
