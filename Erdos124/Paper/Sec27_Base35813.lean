import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 8, 13}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 8, 13}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `193` entries for the `10` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·84 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base35813

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 8, 13}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 84

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (8, 1), (3, 2), (13, 1),
   (5, 2), (3, 3), (8, 2), (3, 4), (5, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (8, 1), (3, 2), (13, 1),
   (5, 2), (3, 3), (8, 2), (3, 4), (5, 3),
   (13, 2), (3, 5), (8, 3), (5, 4), (3, 6),
   (3, 7), (13, 3), (5, 5), (8, 4), (3, 8),
   (5, 6), (3, 9), (13, 4), (8, 5), (3, 10),
   (5, 7), (3, 11), (8, 6), (13, 5), (5, 8),
   (3, 12), (3, 13), (5, 9), (8, 7), (3, 14),
   (13, 6), (5, 10), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 276 + 84 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     141, 125, 142, 126, 149, 143, 127, 154, 161, 151, 155, 266,
     194, 157, 168, 158, 165, 169, 159, 170, 198, 167, 171, 178,
     203, 173, 179, 174, 211, 181, 175, 182, 186, 214, 183, 187,
     215, 219, 189, 299, 190, 232, 222, 191, 233, 223, 234, 303,
     231, 235, 242, 311, 237, 243, 238, 317, 245, 239, 246, 250,
     319, 247, 251, 362]
  , [     385, 253, 363, 254, 538, 365, 255, 366, 389, 373, 367, 374,
     378, 391, 375, 379, 554, 397, 381, 398, 382, 405, 399, 383,
     410, 417, 407, 411, 566, 450, 413, 424, 414, 421, 425, 415,
     426, 454, 423, 427, 434, 459, 429, 435, 430, 467, 437, 431,
     438, 442, 470, 439, 443, 471, 475, 445, 634, 446, 488, 478,
     447, 489, 479, 490]
  , [     638, 487, 491, 498, 666, 493, 499, 494, 778, 501, 495, 502,
     506, 677, 503, 507, 682, 710, 509, 683, 510, 715, 685, 511,
     686, 723, 693, 687, 694, 698, 726, 695, 699, 727, 731, 701,
     811, 702, 744, 734, 703, 745, 735, 746, 815, 743, 747, 754,
     823, 749, 755, 750, 829, 757, 751, 758, 762, 831, 759, 763,
     874, 897, 765, 875]
  , [     766]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 193,
    maskSum lsU (getMask i) = i + 84 := by decide

theorem M_ok : ∀ i ∈ Finset.range 193,
    maskSum lsU (getMask i) = i + 84 := by
  intro i hi
  have hi' : i < 193 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 84 ≤ n → n ≤ 276 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 84), ?_⟩
  have h := M_ok (n - 84) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 84 ≤ n → n + 84 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 84 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 84 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (84 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base35813
