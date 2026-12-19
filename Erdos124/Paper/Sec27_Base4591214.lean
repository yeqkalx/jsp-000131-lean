import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 9, 12, 14}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 9, 12, 14}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `178` entries for the `10` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·89 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4591214

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 9, 12, 14}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 89

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (9, 1), (12, 1), (14, 1),
   (4, 2), (5, 2), (4, 3), (9, 2), (5, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (9, 1), (12, 1), (14, 1),
   (4, 2), (5, 2), (4, 3), (9, 2), (5, 3),
   (12, 2), (14, 2), (4, 4), (5, 4), (9, 3),
   (4, 5), (12, 3), (14, 3), (5, 5), (4, 6),
   (9, 4), (5, 6), (4, 7), (12, 4), (14, 4),
   (9, 5), (4, 8), (5, 7), (12, 5), (4, 9),
   (5, 8), (9, 6), (14, 5), (4, 10), (5, 9),
   (12, 6), (4, 11), (9, 7), (14, 6), (5, 10)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 266 + 89 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     141, 142, 149, 150, 165, 143, 154, 151, 170, 167, 155, 274,
     171, 197, 157, 158, 173, 174, 181, 159, 225, 175, 186, 183,
     279, 205, 187, 213, 214, 229, 189, 190, 215, 234, 231, 191,
     287, 235, 303, 221, 222, 237, 238, 245, 223, 342, 239, 250,
     247, 343, 362, 251, 319, 522, 363, 253, 254, 350, 365, 366,
     255, 351, 526, 367]
  , [     378, 375, 527, 538, 379, 389, 390, 539, 381, 382, 391, 402,
     417, 383, 558, 403, 543, 397, 398, 405, 406, 421, 399, 410,
     407, 426, 423, 411, 574, 427, 453, 413, 414, 429, 430, 437,
     415, 481, 431, 442, 439, 607, 461, 443, 469, 470, 485, 445,
     446, 471, 490, 487, 447, 638, 491, 658, 477, 478, 493, 494,
     501, 479, 654, 495]
  , [     506, 503, 655, 666, 507, 682, 679, 667, 509, 510, 709, 669,
     670, 511, 686, 693, 671, 737, 687, 698, 695, 791, 717, 699,
     725, 726, 741, 701, 702, 727, 746, 743, 703, 799, 747, 815,
     733, 734, 749, 750, 757, 735, 854, 751, 762, 759, 855, 874,
     763, 831]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 178,
    maskSum lsU (getMask i) = i + 89 := by decide

theorem M_ok : ∀ i ∈ Finset.range 178,
    maskSum lsU (getMask i) = i + 89 := by
  intro i hi
  have hi' : i < 178 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 89 ≤ n → n ≤ 266 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 89), ?_⟩
  have h := M_ok (n - 89) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 89 ≤ n → n + 89 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 89 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 89 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (89 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4591214
