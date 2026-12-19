import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 12, 13, 14}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 12, 13, 14}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `217` entries for the `11` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·164 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38121314

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 12, 13, 14}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 164

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (12, 1), (13, 1),
   (14, 1), (3, 3), (8, 2), (3, 4), (12, 2),
   (13, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (12, 1), (13, 1),
   (14, 1), (3, 3), (8, 2), (3, 4), (12, 2),
   (13, 2), (14, 2), (3, 5), (8, 3), (3, 6),
   (12, 3), (3, 7), (13, 3), (14, 3), (8, 4),
   (3, 8), (3, 9), (12, 4), (13, 4), (8, 5),
   (14, 4), (3, 10), (3, 11), (12, 5), (8, 6),
   (13, 5), (3, 12), (14, 5), (3, 13), (8, 7),
   (12, 6), (3, 14), (13, 6), (14, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 380 + 164 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     382, 391, 396, 383, 395, 397, 405, 421, 432, 409, 398, 406,
     422, 399, 407, 412, 428, 411, 413, 429, 437, 464, 480, 414,
     430, 438, 415, 431, 439, 444, 468, 443, 445, 469, 485, 496,
     473, 446, 470, 486, 447, 471, 476, 492, 475, 477, 493, 501,
     1070, 606, 478, 494, 502, 479, 495, 503, 508, 635, 507, 509,
     657, 646, 1110, 638]
  , [     510, 652, 639, 511, 653, 661, 677, 688, 665, 654, 662, 678,
     655, 663, 668, 684, 667, 669, 685, 693, 720, 736, 670, 686,
     694, 671, 687, 695, 700, 724, 699, 701, 725, 741, 752, 729,
     702, 726, 742, 703, 727, 732, 748, 731, 733, 749, 757, 827,
     829, 734, 750, 758, 735, 751, 759, 764, 831, 763, 765, 876,
     859, 861, 877, 766]
  , [     897, 1239, 767, 878, 886, 863, 879, 887, 892, 901, 891, 893,
     905, 913, 902, 1271, 894, 903, 908, 895, 907, 909, 917, 933,
     944, 921, 910, 918, 934, 911, 919, 924, 940, 923, 925, 941,
     949, 976, 992, 926, 942, 950, 927, 943, 951, 956, 980, 955,
     957, 981, 997, 1008, 985, 958, 982, 998, 959, 983, 988, 1004,
     987, 989, 1005, 1013]
  , [     1438, 1454, 990, 1006, 1014, 991, 1007, 1015, 1020, 1469, 1019, 1021,
     1520, 1497, 1470, 1494, 1022, 1471, 1495, 1023, 1516, 1499, 1501, 1517,
     1525]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 217,
    maskSum lsU (getMask i) = i + 164 := by decide

theorem M_ok : ∀ i ∈ Finset.range 217,
    maskSum lsU (getMask i) = i + 164 := by
  intro i hi
  have hi' : i < 217 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 164 ≤ n → n ≤ 380 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 164), ?_⟩
  have h := M_ok (n - 164) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 164 ≤ n → n + 164 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 164 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 164 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (164 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base38121314
