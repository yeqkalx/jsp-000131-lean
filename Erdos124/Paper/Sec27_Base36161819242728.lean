import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 16, 18, 19, 24, 27, 28}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 16, 18, 19, 24, 27, 28}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `30` entries for the `7` smallest labels of the row; the remaining
`46` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·33 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base36161819242728

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 16, 18, 19, 24, 27, 28}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 33

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (16, 1), (18, 1),
   (19, 1), (24, 1)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (16, 1), (18, 1),
   (19, 1), (24, 1), (3, 3), (27, 1), (28, 1),
   (6, 2), (3, 4), (6, 3), (3, 5), (16, 2),
   (18, 2), (19, 2), (24, 2), (3, 6), (27, 2),
   (28, 2), (6, 4), (3, 7), (16, 3), (18, 3),
   (3, 8), (19, 3), (6, 5), (24, 3), (3, 9),
   (27, 3), (28, 3), (6, 6), (3, 10), (16, 4),
   (18, 4), (19, 4), (3, 11), (6, 7), (24, 4),
   (3, 12), (27, 4), (28, 4), (16, 5), (3, 13),
   (6, 8), (18, 5), (19, 5), (3, 14), (24, 5),
   (6, 9), (3, 15), (27, 5)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 62 + 33 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     22, 15, 40, 23, 25, 41, 70, 26, 42, 71, 27, 43,
     81, 29, 45, 82, 30, 46, 83, 31, 47, 85, 55, 57,
     86, 79, 58, 87, 89, 59]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 30,
    maskSum lsU (getMask i) = i + 33 := by decide

theorem M_ok : ∀ i ∈ Finset.range 30,
    maskSum lsU (getMask i) = i + 33 := by
  intro i hi
  have hi' : i < 30 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 33 ≤ n → n ≤ 62 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 33), ?_⟩
  have h := M_ok (n - 33) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 33 ≤ n → n + 33 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 33 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 33 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (33 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

/-- A concrete instance: `D = {3, 6, 16, 18, 19, 24, 27, 28}`. -/
def D₁ : Finset ℕ := {3, 6, 16, 18, 19, 24, 27, 28}

theorem sigma_D₁ : ∑ d ∈ D₁, (d - 1 : ℚ)⁻¹ = 1372441 / 1372410 := by
  unfold D₁; norm_num

theorem B_D₁ : ∑ d ∈ D₁, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 12351721 / 1372410 := by
  unfold D₁; norm_num

theorem erdos124_D₁ : ∀ᶠ n in atTop, n ∈ ∑ d ∈ D₁, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_contains (D := D₁) (by decide) (by decide) ?_ ?_
  · rw [sigma_D₁]; norm_num
  · rw [B_D₁, sigma_D₁]; norm_num

end Erdos124.Paper.Base36161819242728
