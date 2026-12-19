import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 6, 7, 12, 17}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 6, 7, 12, 17}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `84` entries for the `8` smallest labels of the row; the remaining
`31` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·32 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4671217

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 6, 7, 12, 17}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 32

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (7, 1), (12, 1), (4, 2),
   (17, 1), (6, 2), (7, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (7, 1), (12, 1), (4, 2),
   (17, 1), (6, 2), (7, 2), (4, 3), (12, 2),
   (6, 3), (4, 4), (17, 2), (7, 3), (4, 5),
   (6, 4), (12, 3), (7, 4), (4, 6), (17, 3),
   (6, 5), (4, 7), (7, 5), (12, 4), (6, 6),
   (4, 8), (17, 4), (7, 6), (12, 5), (4, 9),
   (6, 7), (7, 7), (4, 10), (17, 5), (6, 8),
   (12, 6), (4, 11), (7, 8), (6, 9)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 115 + 32 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     25, 23, 26, 28, 44, 49, 27, 29, 45, 30, 46, 51,
     53, 31, 47, 69, 72, 57, 55, 58, 60, 71, 74, 59,
     61, 97, 62, 77, 100, 78, 63, 85, 88, 79, 102, 138,
     89, 87, 90, 92, 108, 113, 91, 93, 109, 94, 110, 115,
     117, 95, 111, 154, 156, 121, 119, 122, 124, 173, 158, 123,
     125, 181, 126, 175]
  , [     197, 200, 127, 183, 186, 188, 199, 202, 187, 189, 225, 190,
     205, 228, 206, 191, 213, 216, 207, 230]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 84,
    maskSum lsU (getMask i) = i + 32 := by decide

theorem M_ok : ∀ i ∈ Finset.range 84,
    maskSum lsU (getMask i) = i + 32 := by
  intro i hi
  have hi' : i < 84 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 32 ≤ n → n ≤ 115 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 32), ?_⟩
  have h := M_ok (n - 32) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 32 ≤ n → n + 32 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 32 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 32 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (32 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4671217
