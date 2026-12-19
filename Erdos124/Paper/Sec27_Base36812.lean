import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 8, 12}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 8, 12}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `267` entries for the `10` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·62 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base36812

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 8, 12}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 62

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (8, 1), (3, 2), (12, 1),
   (3, 3), (6, 2), (8, 2), (3, 4), (12, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (8, 1), (3, 2), (12, 1),
   (3, 3), (6, 2), (8, 2), (3, 4), (12, 2),
   (6, 3), (3, 5), (8, 3), (3, 6), (6, 4),
   (12, 3), (3, 7), (8, 4), (3, 8), (6, 5),
   (3, 9), (12, 4), (8, 5), (6, 6), (3, 10),
   (3, 11), (12, 5), (8, 6), (6, 7), (3, 12),
   (3, 13), (6, 8), (8, 7), (12, 6), (3, 14),
   (6, 9), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 328 + 62 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     62, 90, 128, 63, 91, 129, 93, 98, 130, 94, 99, 131,
     95, 105, 137, 102, 106, 138, 103, 107, 139, 109, 115, 147,
     110, 121, 153, 111, 122, 154, 119, 123, 155, 125, 157, 162,
     126, 158, 163, 127, 159, 169, 270, 166, 170, 271, 167, 171,
     279, 173, 179, 285, 174, 185, 286, 175, 186, 287, 183, 187,
     294, 189, 217, 295]
  , [     190, 218, 301, 191, 219, 302, 221, 226, 303, 222, 227, 311,
     223, 233, 317, 230, 234, 318, 231, 235, 319, 237, 243, 349,
     238, 249, 350, 239, 250, 351, 247, 251, 358, 253, 394, 359,
     254, 395, 365, 255, 403, 366, 377, 409, 367, 378, 410, 375,
     379, 411, 381, 413, 418, 382, 414, 419, 383, 415, 425, 550,
     422, 426, 551, 423]
  , [     427, 557, 429, 435, 558, 430, 441, 559, 431, 442, 567, 439,
     443, 573, 445, 473, 574, 446, 474, 575, 447, 475, 605, 477,
     482, 606, 478, 483, 607, 479, 489, 614, 486, 490, 615, 487,
     491, 621, 493, 499, 622, 494, 505, 623, 495, 506, 631, 503,
     507, 637, 509, 674, 638, 510, 675, 639, 511, 681, 782, 678,
     682, 783, 679, 683]
  , [     791, 685, 691, 797, 686, 697, 798, 687, 698, 799, 695, 699,
     806, 701, 729, 807, 702, 730, 813, 703, 731, 814, 733, 738,
     815, 734, 739, 823, 735, 745, 829, 742, 746, 830, 743, 747,
     831, 749, 755, 861, 750, 761, 862, 751, 762, 863, 759, 763,
     870, 765, 906, 871, 766, 907, 877, 767, 915, 878, 889, 921,
     879, 890, 922, 887]
  , [     891, 923, 893, 925, 930, 894, 926, 931, 895, 927, 937]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 267,
    maskSum lsU (getMask i) = i + 62 := by decide

theorem M_ok : ∀ i ∈ Finset.range 267,
    maskSum lsU (getMask i) = i + 62 := by
  intro i hi
  have hi' : i < 267 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 62 ≤ n → n ≤ 328 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 62), ?_⟩
  have h := M_ok (n - 62) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 62 ≤ n → n + 62 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 62 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 62 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (62 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base36812
