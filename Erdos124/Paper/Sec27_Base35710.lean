import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 7, 10}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 7, 10}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `88` entries for the `8` smallest labels of the row; the remaining
`32` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·24 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base35710

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 7, 10}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 24

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (7, 1), (3, 2), (10, 1),
   (5, 2), (3, 3), (7, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (7, 1), (3, 2), (10, 1),
   (5, 2), (3, 3), (7, 2), (3, 4), (10, 2),
   (5, 3), (3, 5), (7, 3), (5, 4), (3, 6),
   (10, 3), (3, 7), (7, 4), (5, 5), (3, 8),
   (10, 4), (5, 6), (7, 5), (3, 9), (3, 10),
   (5, 7), (10, 5), (7, 6), (3, 11), (5, 8),
   (3, 12), (7, 7), (10, 6), (3, 13), (5, 9),
   (3, 14), (7, 8), (5, 10), (10, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 111 + 24 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     15, 23, 28, 27, 33, 29, 34, 30, 36, 35, 31, 37,
     72, 38, 49, 42, 39, 44, 43, 51, 45, 53, 46, 54,
     78, 47, 55, 60, 59, 92, 61, 97, 62, 98, 94, 63,
     99, 95, 101, 138, 102, 113, 106, 103, 108, 107, 115, 109,
     117, 110, 118, 156, 111, 119, 124, 123, 158, 125, 163, 126,
     165, 200, 127, 177]
  , [     170, 167, 172, 171, 179, 173, 181, 174, 182, 206, 175, 183,
     188, 187, 220, 189, 225, 190, 226, 222, 191, 227, 223, 229]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 88,
    maskSum lsU (getMask i) = i + 24 := by decide

theorem M_ok : ∀ i ∈ Finset.range 88,
    maskSum lsU (getMask i) = i + 24 := by
  intro i hi
  have hi' : i < 88 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 24 ≤ n → n ≤ 111 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 24), ?_⟩
  have h := M_ok (n - 24) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 24 ≤ n → n + 24 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 24 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 24 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (24 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

/-- A concrete instance: `D = {3, 5, 7, 10}`. -/
def D₁ : Finset ℕ := {3, 5, 7, 10}

theorem sigma_D₁ : ∑ d ∈ D₁, (d - 1 : ℚ)⁻¹ = 37 / 36 := by
  unfold D₁; norm_num

theorem B_D₁ : ∑ d ∈ D₁, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 181 / 36 := by
  unfold D₁; norm_num

theorem erdos124_D₁ : ∀ᶠ n in atTop, n ∈ ∑ d ∈ D₁, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_contains (D := D₁) (by decide) (by decide) ?_ ?_
  · rw [sigma_D₁]; norm_num
  · rw [B_D₁, sigma_D₁]; norm_num

end Erdos124.Paper.Base35710
