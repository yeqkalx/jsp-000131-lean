import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 11, 13, 23}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 11, 13, 23}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `201` entries for the `10` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·80 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38111323

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 11, 13, 23}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 80

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (11, 1), (13, 1),
   (23, 1), (3, 3), (8, 2), (3, 4), (11, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (11, 1), (13, 1),
   (23, 1), (3, 3), (8, 2), (3, 4), (11, 2),
   (13, 2), (3, 5), (8, 3), (23, 2), (3, 6),
   (11, 3), (3, 7), (13, 3), (8, 4), (3, 8),
   (23, 3), (11, 4), (3, 9), (13, 4), (8, 5),
   (3, 10), (11, 5), (3, 11), (8, 6), (23, 4),
   (13, 5), (3, 12), (3, 13), (11, 6), (8, 7),
   (3, 14), (13, 6), (23, 5), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 280 + 80 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     118, 111, 122, 119, 135, 123, 125, 141, 147, 149, 161, 126,
     142, 261, 127, 143, 154, 151, 163, 155, 157, 169, 195, 177,
     166, 158, 170, 167, 159, 171, 173, 179, 181, 203, 185, 174,
     213, 182, 175, 186, 183, 214, 187, 189, 215, 227, 219, 221,
     190, 309, 241, 191, 222, 234, 231, 223, 235, 237, 243, 245,
     317, 249, 238, 347]
  , [     246, 239, 250, 247, 319, 251, 253, 359, 351, 363, 365, 254,
     373, 389, 255, 366, 561, 374, 367, 378, 375, 391, 379, 381,
     397, 403, 405, 417, 382, 398, 566, 383, 399, 410, 407, 419,
     411, 413, 425, 451, 433, 422, 414, 426, 423, 415, 427, 429,
     435, 437, 459, 441, 430, 469, 438, 431, 442, 439, 470, 443,
     445, 471, 483, 475]
  , [     477, 446, 661, 497, 447, 478, 490, 487, 479, 491, 493, 499,
     501, 669, 505, 494, 689, 502, 495, 506, 503, 671, 507, 509,
     691, 693, 715, 697, 510, 725, 694, 511, 698, 695, 726, 699,
     701, 727, 739, 731, 733, 702, 821, 753, 703, 734, 746, 743,
     735, 747, 749, 755, 757, 829, 761, 750, 859, 758, 751, 762,
     759, 831, 763, 765]
  , [     871, 863, 875, 877, 766, 885, 901, 767, 878]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 201,
    maskSum lsU (getMask i) = i + 80 := by decide

theorem M_ok : ∀ i ∈ Finset.range 201,
    maskSum lsU (getMask i) = i + 80 := by
  intro i hi
  have hi' : i < 201 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 80 ≤ n → n ≤ 280 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 80), ?_⟩
  have h := M_ok (n - 80) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 80 ≤ n → n + 80 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 80 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 80 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (80 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base38111323
