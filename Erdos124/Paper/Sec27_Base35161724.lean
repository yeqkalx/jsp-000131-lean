import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 16, 17, 24}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 16, 17, 24}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `160` entries for the `9` smallest labels of the row; the remaining
`31` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·24 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base35161724

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 16, 17, 24}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 24

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (16, 1), (17, 1),
   (24, 1), (5, 2), (3, 3), (3, 4)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (16, 1), (17, 1),
   (24, 1), (5, 2), (3, 3), (3, 4), (5, 3),
   (3, 5), (16, 2), (17, 2), (24, 2), (5, 4),
   (3, 6), (3, 7), (5, 5), (16, 3), (17, 3),
   (3, 8), (24, 3), (5, 6), (3, 9), (3, 10),
   (16, 4), (5, 7), (17, 4), (3, 11), (24, 4),
   (5, 8), (3, 12), (16, 5), (17, 5), (3, 13),
   (5, 9), (3, 14), (24, 5), (5, 10), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 183 + 24 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     11, 12, 20, 33, 13, 21, 14, 22, 35, 15, 23, 131,
     25, 69, 26, 70, 40, 27, 28, 41, 49, 29, 50, 30,
     43, 44, 31, 84, 45, 53, 46, 54, 86, 47, 55, 87,
     57, 89, 58, 90, 197, 59, 60, 92, 105, 61, 93, 62,
     94, 107, 63, 95, 172, 109, 117, 110, 118, 174, 111, 119,
     175, 121, 215, 122]
  , [     217, 186, 123, 124, 187, 188, 125, 233, 126, 221, 190, 127,
     235, 191, 223, 274, 237, 245, 238, 246, 289, 239, 247, 270,
     249, 291, 250, 279, 387, 251, 252, 282, 326, 253, 283, 254,
     297, 305, 255, 306, 286, 299, 300, 287, 340, 301, 309, 302,
     310, 342, 303, 311, 343, 313, 345, 314, 346, 453, 315, 316,
     348, 361, 317, 349]
  , [     318, 350, 363, 319, 351, 428, 365, 373, 366, 374, 430, 367,
     375, 431, 377, 471, 378, 473, 442, 379, 380, 443, 444, 381,
     489, 382, 477, 446, 383, 491, 447, 479]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 160,
    maskSum lsU (getMask i) = i + 24 := by decide

theorem M_ok : ∀ i ∈ Finset.range 160,
    maskSum lsU (getMask i) = i + 24 := by
  intro i hi
  have hi' : i < 160 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 24 ≤ n → n ≤ 183 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base35161724
