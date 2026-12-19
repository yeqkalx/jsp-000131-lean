import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 8, 11, 14}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 8, 11, 14}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `190` entries for the `9` smallest labels of the row; the remaining
`31` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·11 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4581114

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 8, 11, 14}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 11

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (11, 1), (14, 1),
   (4, 2), (5, 2), (4, 3), (8, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (11, 1), (14, 1),
   (4, 2), (5, 2), (4, 3), (8, 2), (11, 2),
   (5, 3), (14, 2), (4, 4), (8, 3), (5, 4),
   (4, 5), (11, 3), (14, 3), (5, 5), (4, 6),
   (8, 4), (11, 4), (5, 6), (4, 7), (8, 5),
   (14, 4), (4, 8), (5, 7), (11, 5), (4, 9),
   (8, 6), (5, 8), (14, 5), (4, 10), (11, 6),
   (5, 9), (8, 7), (4, 11), (14, 6), (5, 10)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 200 + 11 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     8, 5, 6, 16, 9, 10, 7, 17, 12, 11, 34, 20,
     13, 14, 24, 21, 22, 15, 25, 26, 23, 42, 28, 27,
     44, 43, 29, 30, 45, 46, 56, 31, 54, 47, 57, 58,
     55, 77, 60, 59, 85, 86, 61, 62, 90, 87, 106, 63,
     91, 108, 107, 93, 94, 109, 110, 120, 95, 118, 111, 121,
     122, 119, 131, 124]
  , [     123, 133, 134, 125, 126, 138, 135, 145, 127, 139, 162, 148,
     141, 142, 152, 149, 150, 143, 153, 154, 151, 170, 156, 155,
     172, 171, 157, 158, 173, 174, 184, 159, 182, 175, 185, 186,
     183, 205, 188, 187, 213, 214, 189, 190, 218, 215, 234, 191,
     219, 236, 235, 221, 222, 237, 238, 248, 223, 246, 239, 249,
     250, 247, 387, 252]
  , [     251, 389, 390, 253, 254, 394, 391, 401, 255, 395, 418, 404,
     397, 398, 408, 405, 406, 399, 409, 410, 407, 426, 412, 411,
     428, 427, 413, 414, 429, 430, 440, 415, 438, 431, 441, 442,
     439, 461, 444, 443, 469, 470, 445, 446, 474, 471, 490, 447,
     475, 492, 491, 477, 478, 493, 494, 504, 479, 502, 495, 505,
     506, 503]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 190,
    maskSum lsU (getMask i) = i + 11 := by decide

theorem M_ok : ∀ i ∈ Finset.range 190,
    maskSum lsU (getMask i) = i + 11 := by
  intro i hi
  have hi' : i < 190 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 11 ≤ n → n ≤ 200 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 11), ?_⟩
  have h := M_ok (n - 11) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 11 ≤ n → n + 11 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 11 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 11 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (11 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4581114
