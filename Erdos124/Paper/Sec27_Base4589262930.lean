import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 8, 9, 26, 29, 30}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 8, 9, 26, 29, 30}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `79` entries for the `9` smallest labels of the row; the remaining
`39` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·37 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4589262930

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 8, 9, 26, 29, 30}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 37

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (9, 1), (4, 2),
   (5, 2), (26, 1), (29, 1), (30, 1)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (9, 1), (4, 2),
   (5, 2), (26, 1), (29, 1), (30, 1), (4, 3),
   (8, 2), (9, 2), (5, 3), (4, 4), (8, 3),
   (5, 4), (26, 2), (9, 3), (29, 2), (30, 2),
   (4, 5), (5, 5), (4, 6), (8, 4), (9, 4),
   (5, 6), (4, 7), (26, 3), (29, 3), (30, 3),
   (8, 5), (9, 5), (4, 8), (5, 7), (4, 9),
   (8, 6), (5, 8), (26, 4), (9, 6), (29, 4),
   (30, 4), (4, 10), (5, 9), (8, 7), (4, 11),
   (9, 7), (5, 10), (26, 5)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 115 + 37 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     29, 30, 42, 74, 48, 31, 43, 75, 49, 45, 46, 78,
     52, 51, 47, 79, 53, 54, 58, 90, 149, 55, 59, 91,
     322, 61, 62, 94, 106, 157, 63, 95, 107, 176, 113, 109,
     110, 177, 116, 115, 111, 180, 117, 118, 122, 181, 182, 119,
     123, 346, 183, 125, 126, 347, 189, 190, 127, 234, 362, 191,
     223, 235, 363, 241]
  , [     237, 238, 366, 244, 243, 239, 367, 245, 246, 250, 378, 437,
     247, 251, 379]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 79,
    maskSum lsU (getMask i) = i + 37 := by decide

theorem M_ok : ∀ i ∈ Finset.range 79,
    maskSum lsU (getMask i) = i + 37 := by
  intro i hi
  have hi' : i < 79 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 37 ≤ n → n ≤ 115 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 37), ?_⟩
  have h := M_ok (n - 37) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 37 ≤ n → n + 37 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 37 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 37 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (37 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4589262930
