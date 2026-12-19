import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 12, 13, 14}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 12, 13, 14}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `231` entries for the `11` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·149 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base37121314

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 12, 13, 14}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 149

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (12, 1), (13, 1),
   (14, 1), (3, 3), (7, 2), (3, 4), (12, 2),
   (13, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (12, 1), (13, 1),
   (14, 1), (3, 3), (7, 2), (3, 4), (12, 2),
   (13, 2), (14, 2), (3, 5), (7, 3), (3, 6),
   (12, 3), (3, 7), (13, 3), (7, 4), (14, 3),
   (3, 8), (7, 5), (3, 9), (12, 4), (13, 4),
   (14, 4), (3, 10), (7, 6), (3, 11), (12, 5),
   (13, 5), (3, 12), (14, 5), (7, 7), (3, 13),
   (12, 6), (3, 14), (13, 6), (7, 8), (14, 6),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 379 + 149 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     350, 366, 374, 351, 367, 375, 405, 380, 379, 398, 381, 422,
     399, 407, 382, 412, 411, 383, 413, 429, 437, 464, 414, 430,
     438, 415, 431, 439, 466, 444, 443, 467, 445, 469, 485, 496,
     446, 470, 486, 447, 471, 487, 476, 475, 491, 477, 493, 501,
     613, 478, 494, 502, 479, 495, 503, 615, 508, 507, 619, 509,
     621, 629, 1070, 510]
  , [     622, 630, 511, 623, 631, 661, 636, 635, 654, 637, 678, 655,
     663, 638, 668, 667, 639, 669, 685, 693, 720, 670, 686, 694,
     671, 687, 695, 722, 700, 699, 723, 701, 725, 741, 752, 702,
     726, 742, 703, 727, 743, 732, 731, 747, 733, 749, 757, 795,
     734, 750, 758, 735, 751, 759, 814, 764, 763, 815, 765, 850,
     828, 827, 766, 829]
  , [     853, 767, 880, 830, 854, 870, 831, 855, 871, 860, 859, 875,
     861, 877, 885, 1326, 862, 878, 886, 863, 879, 887, 917, 892,
     891, 910, 893, 934, 911, 919, 894, 924, 923, 895, 925, 941,
     949, 976, 926, 942, 950, 927, 943, 951, 978, 956, 955, 979,
     957, 981, 997, 1008, 958, 982, 998, 959, 983, 999, 988, 987,
     1003, 989, 1005, 1013]
  , [     1454, 990, 1006, 1014, 991, 1007, 1015, 1467, 1020, 1019, 1493, 1021,
     1520, 1470, 1494, 1022, 1471, 1495, 1023, 1500, 1499, 1515, 1501, 1517,
     1525, 1637, 1502, 1518, 1526, 1503, 1519, 1527, 1639, 1532, 1531, 1643,
     1533, 1645, 1653]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 231,
    maskSum lsU (getMask i) = i + 149 := by decide

theorem M_ok : ∀ i ∈ Finset.range 231,
    maskSum lsU (getMask i) = i + 149 := by
  intro i hi
  have hi' : i < 231 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 149 ≤ n → n ≤ 379 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 149), ?_⟩
  have h := M_ok (n - 149) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 149 ≤ n → n + 149 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 149 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 149 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (149 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base37121314
