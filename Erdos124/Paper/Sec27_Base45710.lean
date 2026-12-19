import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 7, 10}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 7, 10}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `193` entries for the `9` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·44 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base45710

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 7, 10}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 44

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (7, 1), (10, 1), (4, 2),
   (5, 2), (7, 2), (4, 3), (10, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (7, 1), (10, 1), (4, 2),
   (5, 2), (7, 2), (4, 3), (10, 2), (5, 3),
   (4, 4), (7, 3), (5, 4), (10, 3), (4, 5),
   (7, 4), (5, 5), (4, 6), (10, 4), (5, 6),
   (4, 7), (7, 5), (4, 8), (5, 7), (10, 5),
   (7, 6), (4, 9), (5, 8), (7, 7), (10, 6),
   (4, 10), (5, 9), (4, 11), (7, 8), (5, 10),
   (10, 7)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 236 + 44 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     43, 49, 45, 46, 52, 64, 51, 47, 53, 54, 66, 57,
     58, 55, 60, 72, 59, 70, 61, 62, 74, 71, 76, 63,
     75, 81, 77, 78, 84, 131, 83, 79, 85, 86, 97, 89,
     90, 87, 92, 99, 91, 101, 93, 94, 105, 106, 103, 95,
     150, 107, 113, 109, 110, 116, 163, 115, 111, 117, 118, 169,
     121, 122, 119, 124]
  , [     171, 123, 173, 125, 126, 192, 179, 175, 127, 182, 194, 185,
     186, 183, 188, 200, 187, 198, 189, 190, 202, 199, 204, 191,
     203, 209, 205, 206, 212, 285, 211, 207, 213, 214, 225, 217,
     218, 215, 220, 227, 219, 229, 221, 222, 233, 234, 231, 223,
     314, 235, 241, 237, 238, 244, 317, 243, 239, 245, 246, 319,
     249, 250, 247, 252]
  , [     340, 251, 339, 253, 254, 342, 353, 345, 255, 343, 348, 355,
     347, 357, 349, 350, 361, 362, 359, 351, 406, 363, 369, 365,
     366, 372, 419, 371, 367, 373, 374, 425, 377, 378, 375, 380,
     427, 379, 429, 381, 382, 448, 435, 431, 383, 438, 450, 441,
     442, 439, 444, 456, 443, 454, 445, 446, 458, 455, 460, 447,
     459, 465, 461, 462]
  , [     468]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 193,
    maskSum lsU (getMask i) = i + 44 := by decide

theorem M_ok : ∀ i ∈ Finset.range 193,
    maskSum lsU (getMask i) = i + 44 := by
  intro i hi
  have hi' : i < 193 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 44 ≤ n → n ≤ 236 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 44), ?_⟩
  have h := M_ok (n - 44) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 44 ≤ n → n + 44 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 44 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 44 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (44 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base45710
