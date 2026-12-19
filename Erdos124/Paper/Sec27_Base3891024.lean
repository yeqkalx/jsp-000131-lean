import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 9, 10, 24}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 9, 10, 24}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `185` entries for the `10` smallest labels of the row; the remaining
`31` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·66 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3891024

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 9, 10, 24}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 66

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (9, 1), (10, 1),
   (24, 1), (3, 3), (8, 2), (3, 4), (9, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (9, 1), (10, 1),
   (24, 1), (3, 3), (8, 2), (3, 4), (9, 2),
   (10, 2), (3, 5), (8, 3), (24, 2), (3, 6),
   (9, 3), (10, 3), (3, 7), (8, 4), (3, 8),
   (9, 4), (10, 4), (24, 3), (3, 9), (8, 5),
   (3, 10), (9, 5), (10, 5), (3, 11), (8, 6),
   (24, 4), (3, 12), (9, 6), (10, 6), (3, 13),
   (8, 7), (3, 14), (9, 7), (24, 5), (10, 7),
   (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 250 + 66 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     95, 129, 102, 108, 116, 103, 109, 117, 144, 131, 133, 110,
     118, 124, 111, 119, 125, 148, 135, 141, 149, 126, 160, 258,
     127, 150, 156, 143, 151, 157, 162, 164, 176, 163, 158, 177,
     195, 159, 209, 166, 172, 180, 167, 173, 181, 199, 205, 213,
     174, 182, 188, 175, 183, 189, 207, 215, 221, 226, 190, 240,
     227, 191, 241, 333]
  , [     223, 302, 230, 236, 244, 231, 237, 245, 343, 349, 354, 238,
     246, 252, 239, 247, 253, 351, 385, 358, 364, 254, 359, 365,
     255, 400, 387, 389, 366, 374, 380, 367, 375, 381, 404, 391,
     397, 405, 382, 416, 770, 383, 406, 412, 399, 407, 413, 418,
     420, 432, 419, 414, 433, 451, 415, 465, 422, 428, 436, 423,
     429, 437, 455, 461]
  , [     469, 430, 438, 444, 431, 439, 445, 463, 471, 477, 482, 446,
     496, 483, 447, 497, 845, 479, 814, 486, 492, 500, 487, 493,
     501, 855, 861, 866, 494, 502, 508, 495, 503, 509, 863, 897,
     870, 876, 510, 871, 877, 511, 912, 899, 901, 878, 886, 892,
     879, 887, 893, 916, 903, 909, 917, 894, 928]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 185,
    maskSum lsU (getMask i) = i + 66 := by decide

theorem M_ok : ∀ i ∈ Finset.range 185,
    maskSum lsU (getMask i) = i + 66 := by
  intro i hi
  have hi' : i < 185 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 66 ≤ n → n ≤ 250 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 66), ?_⟩
  have h := M_ok (n - 66) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 66 ≤ n → n + 66 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 66 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 66 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (66 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3891024
