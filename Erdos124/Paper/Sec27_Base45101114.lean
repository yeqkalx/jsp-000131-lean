import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 10, 11, 14}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 10, 11, 14}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `165` entries for the `10` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·103 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base45101114

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 10, 11, 14}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 103

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (10, 1), (11, 1), (14, 1),
   (4, 2), (5, 2), (4, 3), (10, 2), (11, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (10, 1), (11, 1), (14, 1),
   (4, 2), (5, 2), (4, 3), (10, 2), (11, 2),
   (5, 3), (14, 2), (4, 4), (5, 4), (10, 3),
   (4, 5), (11, 3), (14, 3), (5, 5), (4, 6),
   (10, 4), (11, 4), (5, 6), (4, 7), (14, 4),
   (4, 8), (5, 7), (10, 5), (11, 5), (4, 9),
   (5, 8), (14, 5), (10, 6), (4, 10), (11, 6),
   (5, 9), (4, 11), (14, 6), (5, 10), (10, 7)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 267 + 103 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     157, 158, 173, 174, 209, 159, 182, 175, 264, 211, 183, 187,
     188, 232, 213, 214, 189, 190, 234, 215, 219, 191, 235, 236,
     296, 221, 222, 237, 238, 298, 223, 246, 239, 299, 300, 247,
     251, 252, 301, 302, 337, 253, 254, 303, 526, 339, 255, 315,
     316, 360, 341, 342, 317, 318, 362, 343, 347, 319, 363, 364,
     558, 349, 350, 365]
  , [     366, 385, 351, 374, 367, 572, 387, 375, 379, 380, 574, 389,
     390, 381, 382, 401, 391, 395, 383, 606, 403, 404, 397, 398,
     424, 405, 406, 399, 422, 426, 407, 411, 412, 427, 428, 638,
     413, 414, 429, 430, 465, 415, 438, 431, 654, 467, 439, 443,
     444, 488, 469, 470, 445, 446, 490, 471, 475, 447, 491, 492,
     686, 477, 478, 493]
  , [     494, 776, 479, 502, 495, 700, 744, 503, 507, 508, 702, 746,
     727, 509, 510, 747, 748, 808, 511, 734, 749, 750, 810, 735,
     758, 751, 811, 812, 759, 763, 764, 813, 814, 849, 765, 766,
     815]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 165,
    maskSum lsU (getMask i) = i + 103 := by decide

theorem M_ok : ∀ i ∈ Finset.range 165,
    maskSum lsU (getMask i) = i + 103 := by
  intro i hi
  have hi' : i < 165 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 103 ≤ n → n ≤ 267 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 103), ?_⟩
  have h := M_ok (n - 103) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 103 ≤ n → n + 103 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 103 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 103 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (103 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base45101114
