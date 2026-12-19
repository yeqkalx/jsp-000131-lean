import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 6, 8, 10, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 6, 8, 10, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `184` entries for the `9` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·22 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4681019

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 6, 8, 10, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 22

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (8, 1), (10, 1), (4, 2),
   (19, 1), (6, 2), (4, 3), (8, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (8, 1), (10, 1), (4, 2),
   (19, 1), (6, 2), (4, 3), (8, 2), (10, 2),
   (6, 3), (4, 4), (19, 2), (8, 3), (10, 3),
   (4, 5), (6, 4), (4, 6), (8, 4), (19, 3),
   (6, 5), (10, 4), (4, 7), (8, 5), (6, 6),
   (4, 8), (10, 5), (19, 4), (4, 9), (8, 6),
   (6, 7), (10, 6), (4, 10), (6, 8), (8, 7),
   (19, 5), (4, 11), (10, 7), (6, 9)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 205 + 22 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     13, 33, 14, 34, 19, 36, 15, 35, 22, 37, 26, 38,
     23, 42, 27, 39, 29, 43, 30, 45, 66, 46, 31, 51,
     67, 47, 69, 54, 70, 58, 74, 55, 71, 59, 75, 61,
     77, 62, 78, 98, 83, 63, 79, 99, 86, 101, 90, 102,
     87, 106, 91, 103, 93, 107, 94, 109, 134, 110, 95, 115,
     135, 111, 139, 118]
  , [     141, 122, 142, 119, 147, 123, 143, 125, 150, 126, 154, 166,
     151, 127, 155, 167, 157, 171, 158, 173, 194, 174, 159, 179,
     195, 175, 197, 182, 198, 186, 202, 183, 199, 187, 203, 189,
     205, 190, 206, 226, 211, 191, 207, 227, 214, 229, 218, 230,
     215, 234, 219, 231, 221, 235, 222, 237, 390, 238, 223, 243,
     391, 239, 395, 246]
  , [     397, 250, 398, 247, 403, 251, 399, 253, 406, 254, 410, 422,
     407, 255, 411, 423, 413, 427, 414, 429, 450, 430, 415, 435,
     451, 431, 453, 438, 454, 442, 458, 439, 455, 443, 459, 445,
     461, 446, 462, 482, 467, 447, 463, 483, 470, 485, 474, 486,
     471, 490, 475, 487, 477, 491, 478, 493]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 184,
    maskSum lsU (getMask i) = i + 22 := by decide

theorem M_ok : ∀ i ∈ Finset.range 184,
    maskSum lsU (getMask i) = i + 22 := by
  intro i hi
  have hi' : i < 184 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 22 ≤ n → n ≤ 205 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 22), ?_⟩
  have h := M_ok (n - 22) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 22 ≤ n → n + 22 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 22 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 22 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (22 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4681019
