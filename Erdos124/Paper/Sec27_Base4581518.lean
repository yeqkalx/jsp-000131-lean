import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 8, 15, 18}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 8, 15, 18}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `190` entries for the `9` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·15 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4581518

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 8, 15, 18}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 15

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (15, 1), (4, 2),
   (18, 1), (5, 2), (4, 3), (8, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (15, 1), (4, 2),
   (18, 1), (5, 2), (4, 3), (8, 2), (5, 3),
   (15, 2), (4, 4), (18, 2), (8, 3), (5, 4),
   (4, 5), (5, 5), (15, 3), (4, 6), (8, 4),
   (18, 3), (5, 6), (4, 7), (8, 5), (15, 4),
   (4, 8), (5, 7), (18, 4), (4, 9), (8, 6),
   (5, 8), (15, 5), (4, 10), (18, 5), (5, 9),
   (8, 7), (4, 11), (5, 10), (15, 6)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 204 + 15 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     8, 16, 7, 32, 9, 10, 18, 33, 12, 11, 19, 36,
     13, 14, 22, 37, 24, 15, 23, 48, 25, 26, 41, 42,
     28, 27, 44, 43, 29, 30, 45, 46, 54, 31, 56, 47,
     55, 77, 57, 58, 101, 88, 60, 59, 112, 89, 61, 62,
     106, 92, 91, 63, 107, 93, 94, 109, 110, 118, 95, 120,
     111, 119, 134, 121]
  , [     122, 144, 135, 124, 123, 138, 146, 125, 126, 139, 147, 164,
     127, 142, 150, 165, 152, 143, 151, 176, 153, 154, 169, 170,
     156, 155, 172, 171, 157, 158, 173, 174, 182, 159, 184, 175,
     183, 205, 185, 186, 229, 216, 188, 187, 240, 217, 189, 190,
     234, 220, 219, 191, 235, 221, 222, 237, 238, 246, 223, 248,
     239, 247, 390, 249]
  , [     250, 400, 391, 252, 251, 394, 402, 253, 254, 395, 403, 420,
     255, 398, 406, 421, 408, 399, 407, 432, 409, 410, 425, 426,
     412, 411, 428, 427, 413, 414, 429, 430, 438, 415, 440, 431,
     439, 461, 441, 442, 485, 472, 444, 443, 496, 473, 445, 446,
     490, 476, 475, 447, 491, 477, 478, 493, 494, 502, 479, 504,
     495, 503]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 190,
    maskSum lsU (getMask i) = i + 15 := by decide

theorem M_ok : ∀ i ∈ Finset.range 190,
    maskSum lsU (getMask i) = i + 15 := by
  intro i hi
  have hi' : i < 190 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 15 ≤ n → n ≤ 204 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 15), ?_⟩
  have h := M_ok (n - 15) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 15 ≤ n → n + 15 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 15 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 15 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (15 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4581518
