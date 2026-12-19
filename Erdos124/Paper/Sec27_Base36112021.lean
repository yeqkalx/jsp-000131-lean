import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 11, 20, 21}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 11, 20, 21}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `157` entries for the `9` smallest labels of the row; the remaining
`31` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·29 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base36112021

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 11, 20, 21}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 29

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (11, 1), (20, 1),
   (21, 1), (3, 3), (6, 2), (3, 4)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (11, 1), (20, 1),
   (21, 1), (3, 3), (6, 2), (3, 4), (11, 2),
   (6, 3), (3, 5), (20, 2), (21, 2), (3, 6),
   (6, 4), (11, 3), (3, 7), (3, 8), (6, 5),
   (20, 3), (21, 3), (11, 4), (3, 9), (6, 6),
   (3, 10), (20, 4), (11, 5), (3, 11), (21, 4),
   (6, 7), (3, 12), (3, 13), (6, 8), (11, 6),
   (20, 5), (21, 5), (3, 14), (6, 9), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 185 + 29 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     15, 35, 24, 21, 37, 25, 22, 38, 26, 23, 39, 27,
     43, 70, 29, 45, 71, 30, 46, 96, 31, 47, 97, 56,
     53, 98, 57, 54, 99, 58, 55, 101, 59, 86, 102, 61,
     87, 103, 62, 107, 165, 63, 109, 166, 94, 110, 167, 95,
     111, 198, 120, 117, 199, 121, 118, 224, 122, 119, 225, 123,
     181, 226, 125, 182]
  , [     227, 126, 183, 229, 127, 214, 230, 189, 215, 231, 190, 235,
     289, 191, 237, 290, 222, 238, 291, 223, 239, 293, 248, 245,
     294, 249, 246, 295, 250, 247, 326, 251, 301, 327, 253, 302,
     352, 254, 303, 353, 255, 309, 354, 313, 310, 355, 314, 311,
     357, 315, 342, 358, 317, 343, 359, 318, 363, 421, 319, 365,
     422, 350, 366, 423]
  , [     351, 367, 454, 376, 373, 455, 377, 374, 480, 378, 375, 481,
     379, 437, 482, 381, 438, 483, 382, 439, 485, 383, 470, 486,
     445, 471, 487, 446, 491]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 157,
    maskSum lsU (getMask i) = i + 29 := by decide

theorem M_ok : ∀ i ∈ Finset.range 157,
    maskSum lsU (getMask i) = i + 29 := by
  intro i hi
  have hi' : i < 157 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 29 ≤ n → n ≤ 185 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 29), ?_⟩
  have h := M_ok (n - 29) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 29 ≤ n → n + 29 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 29 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 29 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (29 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base36112021
