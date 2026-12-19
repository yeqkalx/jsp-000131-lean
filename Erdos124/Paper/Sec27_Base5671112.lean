import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {5, 6, 7, 11, 12}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {5, 6, 7, 11, 12}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `148` entries for the `10` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·125 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base5671112

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {5, 6, 7, 11, 12}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 125

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (5, 1), (6, 1), (7, 1), (11, 1), (12, 1),
   (5, 2), (6, 2), (7, 2), (11, 2), (5, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (5, 1), (6, 1), (7, 1), (11, 1), (12, 1),
   (5, 2), (6, 2), (7, 2), (11, 2), (5, 3),
   (12, 2), (6, 3), (7, 3), (5, 4), (6, 4),
   (11, 3), (12, 3), (7, 4), (5, 5), (6, 5),
   (11, 4), (5, 6), (7, 5), (12, 4), (6, 6),
   (5, 7), (7, 6), (11, 5), (12, 5), (6, 7),
   (5, 8), (7, 7), (6, 8), (11, 6), (5, 9),
   (12, 6), (7, 8), (5, 10), (6, 9)]

theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide

theorem D₀_nonempty : D₀.Nonempty := by decide

theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ 11 := by decide

theorem bound_Y : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < Y → p.2 < 11 := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ 11 ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)
  have := pow_ge p.1 h1
  unfold labelWeight at h3
  omega

theorem labelsBelow_Y : labelsBelow D₀ 1 Y =
    (D₀ ×ˢ Finset.range 11).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < Y) :=
  labelsBelow_eq_of_range bound_Y (by decide)

theorem labelsBelow_eq : labelsBelow D₀ 1 Y = lsAll.toFinset := by
  rw [labelsBelow_Y]; decide

theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ 1 Y := by
  rw [labelsBelow_eq]; decide

theorem lsU_nodup : lsU.Nodup := by decide

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 272 + 125 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     512, 223, 234, 231, 244, 513, 514, 235, 237, 238, 246, 515,
     265, 249, 239, 247, 521, 522, 267, 251, 253, 254, 523, 525,
     281, 271, 255, 290, 292, 527, 283, 285, 286, 293, 294, 541,
     542, 287, 298, 295, 308, 543, 554, 299, 301, 302, 310, 555,
     329, 313, 303, 311, 388, 569, 331, 315, 317, 318, 390, 571,
     345, 335, 319, 354]
  , [     356, 591, 347, 349, 350, 357, 358, 605, 606, 351, 362, 359,
     372, 420, 618, 363, 365, 366, 374, 422, 621, 377, 367, 375,
     423, 436, 623, 379, 381, 382, 430, 438, 637, 457, 383, 431,
     439, 713, 639, 459, 443, 445, 446, 715, 699, 473, 463, 447,
     482, 484, 719, 475, 477, 478, 485, 486, 733, 734, 479, 490,
     487, 500, 735, 746]
  , [     491, 493, 494, 502, 747, 749, 505, 495, 503, 777, 761, 751,
     507, 509, 510, 779, 763, 765, 766, 511]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 148,
    maskSum lsU (getMask i) = i + 125 := by decide

theorem M_ok : ∀ i ∈ Finset.range 148,
    maskSum lsU (getMask i) = i + 125 := by
  intro i hi
  have hi' : i < 148 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 125 ≤ n → n ≤ 272 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 125), ?_⟩
  have h := M_ok (n - 125) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 125 ≤ n → n + 125 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 125 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 125 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (125 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base5671112
