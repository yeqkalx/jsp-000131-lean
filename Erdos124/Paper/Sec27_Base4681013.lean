import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 6, 8, 10, 13}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 6, 8, 10, 13}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `190` entries for the `9` smallest labels of the row; the remaining
`31` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·16 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4681013

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 6, 8, 10, 13}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 16

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (8, 1), (10, 1), (13, 1),
   (4, 2), (6, 2), (4, 3), (8, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (8, 1), (10, 1), (13, 1),
   (4, 2), (6, 2), (4, 3), (8, 2), (10, 2),
   (13, 2), (6, 3), (4, 4), (8, 3), (10, 3),
   (4, 5), (6, 4), (13, 3), (4, 6), (8, 4),
   (6, 5), (10, 4), (4, 7), (13, 4), (8, 5),
   (6, 6), (4, 8), (10, 5), (4, 9), (8, 6),
   (6, 7), (13, 5), (10, 6), (4, 10), (6, 8),
   (8, 7), (4, 11), (13, 6), (10, 7), (6, 9)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 205 + 16 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     10, 17, 7, 18, 11, 20, 13, 19, 14, 21, 35, 22,
     15, 26, 38, 23, 42, 27, 39, 29, 43, 30, 45, 51,
     46, 31, 66, 54, 47, 58, 67, 55, 69, 59, 70, 61,
     74, 62, 71, 82, 75, 63, 77, 83, 78, 85, 99, 86,
     79, 90, 102, 87, 106, 91, 103, 93, 107, 94, 109, 115,
     110, 95, 134, 118]
  , [     111, 122, 135, 119, 139, 123, 141, 125, 142, 126, 163, 150,
     143, 127, 166, 151, 170, 155, 167, 157, 171, 158, 173, 179,
     174, 159, 194, 182, 175, 186, 195, 183, 197, 187, 198, 189,
     202, 190, 199, 210, 203, 191, 205, 211, 206, 213, 227, 214,
     207, 218, 230, 215, 234, 219, 231, 221, 235, 222, 237, 243,
     238, 223, 390, 246]
  , [     239, 250, 391, 247, 395, 251, 397, 253, 398, 254, 419, 406,
     399, 255, 422, 407, 426, 411, 423, 413, 427, 414, 429, 435,
     430, 415, 450, 438, 431, 442, 451, 439, 453, 443, 454, 445,
     458, 446, 455, 466, 459, 447, 461, 467, 462, 469, 483, 470,
     463, 474, 486, 471, 490, 475, 487, 477, 491, 478, 493, 499,
     494, 479]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 190,
    maskSum lsU (getMask i) = i + 16 := by decide

theorem M_ok : ∀ i ∈ Finset.range 190,
    maskSum lsU (getMask i) = i + 16 := by
  intro i hi
  have hi' : i < 190 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 16 ≤ n → n ≤ 205 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 16), ?_⟩
  have h := M_ok (n - 16) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 16 ≤ n → n + 16 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 16 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 16 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (16 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4681013
