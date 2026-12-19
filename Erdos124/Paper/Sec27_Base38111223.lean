import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 11, 12, 23}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 11, 12, 23}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `164` entries for the `10` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·98 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38111223

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 11, 12, 23}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 98

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (11, 1), (12, 1),
   (23, 1), (3, 3), (8, 2), (3, 4), (11, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (11, 1), (12, 1),
   (23, 1), (3, 3), (8, 2), (3, 4), (11, 2),
   (12, 2), (3, 5), (8, 3), (23, 2), (3, 6),
   (11, 3), (12, 3), (3, 7), (8, 4), (3, 8),
   (23, 3), (11, 4), (3, 9), (12, 4), (8, 5),
   (3, 10), (11, 5), (3, 11), (12, 5), (8, 6),
   (23, 4), (3, 12), (3, 13), (11, 6), (8, 7),
   (12, 6), (3, 14), (23, 5), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 261 + 98 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     155, 157, 196, 169, 177, 197, 158, 201, 170, 159, 180, 171,
     173, 181, 212, 185, 205, 174, 182, 217, 175, 183, 214, 187,
     189, 215, 287, 219, 221, 190, 233, 241, 191, 222, 302, 234,
     223, 244, 235, 237, 245, 317, 249, 519, 238, 246, 318, 239,
     247, 319, 251, 253, 362, 351, 372, 363, 254, 373, 387, 255,
     553, 366, 374, 542]
  , [     367, 375, 394, 379, 381, 395, 397, 405, 569, 382, 448, 398,
     383, 449, 399, 407, 571, 411, 413, 452, 425, 433, 453, 414,
     457, 426, 415, 436, 427, 429, 437, 468, 441, 461, 430, 438,
     473, 431, 439, 470, 443, 445, 471, 635, 475, 477, 446, 489,
     497, 447, 478, 654, 490, 479, 500, 491, 493, 501, 669, 505,
     681, 494, 502, 670]
  , [     495, 503, 671, 507, 509, 685, 693, 724, 697, 510, 686, 694,
     511, 687, 695, 726, 699, 701, 727, 799, 731, 733, 702, 745,
     753, 703, 734, 814, 746, 735, 756, 747, 749, 757, 829, 761]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 164,
    maskSum lsU (getMask i) = i + 98 := by decide

theorem M_ok : ∀ i ∈ Finset.range 164,
    maskSum lsU (getMask i) = i + 98 := by
  intro i hi
  have hi' : i < 164 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 98 ≤ n → n ≤ 261 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 98), ?_⟩
  have h := M_ok (n - 98) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 98 ≤ n → n + 98 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 98 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 98 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (98 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base38111223
