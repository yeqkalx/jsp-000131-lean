import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 8, 9, 28}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 8, 9, 28}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `183` entries for the `10` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·61 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base458928

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 8, 9, 28}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 61

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (9, 1), (4, 2),
   (5, 2), (28, 1), (4, 3), (8, 2), (9, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (9, 1), (4, 2),
   (5, 2), (28, 1), (4, 3), (8, 2), (9, 2),
   (5, 3), (4, 4), (8, 3), (5, 4), (9, 3),
   (28, 2), (4, 5), (5, 5), (4, 6), (8, 4),
   (9, 4), (5, 6), (4, 7), (28, 3), (8, 5),
   (9, 5), (4, 8), (5, 7), (4, 9), (8, 6),
   (5, 8), (9, 6), (28, 4), (4, 10), (5, 9),
   (8, 7), (4, 11), (9, 7), (5, 10)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 243 + 61 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     87, 61, 62, 128, 93, 94, 63, 129, 112, 95, 107, 132,
     113, 109, 110, 133, 116, 115, 111, 144, 117, 118, 122, 145,
     141, 119, 123, 148, 147, 125, 126, 149, 150, 154, 127, 193,
     151, 155, 523, 196, 157, 158, 170, 197, 176, 159, 171, 208,
     177, 173, 174, 209, 180, 179, 175, 212, 181, 182, 186, 213,
     214, 183, 187, 555]
  , [     215, 189, 190, 384, 221, 222, 191, 385, 240, 223, 235, 388,
     241, 237, 238, 389, 244, 243, 239, 400, 245, 246, 250, 401,
     397, 247, 251, 404, 403, 253, 254, 405, 406, 410, 255, 449,
     407, 411, 630, 452, 413, 414, 426, 453, 432, 415, 427, 464,
     433, 429, 430, 465, 436, 435, 431, 468, 437, 438, 442, 469,
     470, 439, 443, 683]
  , [     471, 445, 446, 686, 477, 478, 447, 687, 496, 479, 491, 698,
     497, 493, 494, 699, 500, 499, 495, 702, 501, 502, 506, 703,
     897, 503, 507, 747, 900, 509, 510, 750, 901, 756, 511, 751,
     912, 757, 758, 762, 913, 909, 759, 763, 916, 915, 765, 766,
     917, 918, 922, 767, 961, 919, 923]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 183,
    maskSum lsU (getMask i) = i + 61 := by decide

theorem M_ok : ∀ i ∈ Finset.range 183,
    maskSum lsU (getMask i) = i + 61 := by
  intro i hi
  have hi' : i < 183 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 61 ≤ n → n ≤ 243 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 61), ?_⟩
  have h := M_ok (n - 61) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 61 ≤ n → n + 61 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 61 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 61 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (61 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base458928
