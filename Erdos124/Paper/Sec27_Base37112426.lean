import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 11, 24, 26}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 11, 24, 26}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `126` entries for the `9` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·56 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base37112426

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 11, 24, 26}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 56

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (11, 1), (24, 1),
   (26, 1), (3, 3), (7, 2), (3, 4)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (11, 1), (24, 1),
   (26, 1), (3, 3), (7, 2), (3, 4), (11, 2),
   (3, 5), (7, 3), (24, 2), (26, 2), (3, 6),
   (11, 3), (3, 7), (7, 4), (3, 8), (24, 3),
   (11, 4), (7, 5), (26, 3), (3, 9), (3, 10),
   (7, 6), (11, 5), (3, 11), (24, 4), (26, 4),
   (3, 12), (7, 7), (3, 13), (11, 6), (3, 14),
   (7, 8), (24, 5), (26, 5), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 181 + 56 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     47, 50, 82, 52, 51, 56, 53, 85, 57, 89, 54, 86,
     58, 55, 60, 59, 91, 61, 93, 160, 109, 62, 94, 143,
     63, 95, 148, 111, 114, 149, 116, 115, 120, 117, 201, 121,
     151, 118, 155, 122, 119, 124, 123, 176, 125, 268, 174, 159,
     126, 175, 178, 127, 180, 179, 184, 181, 213, 185, 217, 182,
     214, 186, 183, 188]
  , [     187, 219, 189, 221, 279, 237, 190, 222, 285, 191, 223, 304,
     239, 242, 302, 244, 243, 248, 245, 338, 249, 307, 246, 309,
     250, 247, 252, 251, 342, 253, 311, 316, 315, 254, 317, 349,
     255, 365, 318, 350, 399, 319, 351, 404, 367, 370, 405, 372,
     371, 376, 373, 457, 377, 407, 374, 411, 378, 375, 380, 379,
     432, 381]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 126,
    maskSum lsU (getMask i) = i + 56 := by decide

theorem M_ok : ∀ i ∈ Finset.range 126,
    maskSum lsU (getMask i) = i + 56 := by
  intro i hi
  have hi' : i < 126 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 56 ≤ n → n ≤ 181 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 56), ?_⟩
  have h := M_ok (n - 56) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 56 ≤ n → n + 56 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 56 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 56 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (56 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base37112426
