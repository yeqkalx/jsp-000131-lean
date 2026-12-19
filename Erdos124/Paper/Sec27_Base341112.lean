import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 4, 11, 12}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 4, 11, 12}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `175` entries for the `10` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·87 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base341112

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 4, 11, 12}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 87

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (11, 1), (12, 1),
   (4, 2), (3, 3), (4, 3), (3, 4), (11, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (11, 1), (12, 1),
   (4, 2), (3, 3), (4, 3), (3, 4), (11, 2),
   (12, 2), (3, 5), (4, 4), (3, 6), (4, 5),
   (11, 3), (12, 3), (3, 7), (4, 6), (3, 8),
   (11, 4), (4, 7), (3, 9), (12, 4), (3, 10),
   (4, 8), (11, 5), (3, 11), (12, 5), (4, 9),
   (3, 12), (4, 10), (3, 13), (11, 6), (12, 6),
   (4, 11), (3, 14), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 261 + 87 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     141, 142, 150, 153, 143, 151, 166, 155, 170, 156, 263, 171,
     157, 158, 180, 200, 159, 174, 182, 185, 175, 183, 203, 187,
     204, 188, 284, 205, 189, 190, 217, 207, 191, 230, 219, 234,
     220, 303, 235, 221, 222, 244, 316, 223, 238, 246, 249, 239,
     247, 319, 251, 347, 252, 348, 524, 253, 254, 350, 372, 255,
     351, 366, 374, 377]
  , [     367, 375, 540, 379, 555, 380, 389, 390, 381, 382, 391, 566,
     383, 403, 396, 404, 571, 397, 398, 406, 409, 399, 407, 422,
     411, 426, 412, 603, 427, 413, 414, 436, 456, 415, 430, 438,
     441, 431, 439, 459, 443, 460, 444, 635, 461, 445, 446, 473,
     463, 447, 486, 475, 490, 476, 652, 491, 477, 478, 500, 662,
     479, 494, 502, 505]
  , [     495, 503, 668, 507, 683, 508, 670, 692, 509, 510, 686, 694,
     511, 687, 695, 715, 699, 716, 700, 796, 717, 701, 702, 729,
     719, 703, 742, 731, 746, 732, 815, 747, 733, 734, 756, 828,
     735, 750, 758, 761, 751, 759, 831, 763, 859, 764, 860]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 175,
    maskSum lsU (getMask i) = i + 87 := by decide

theorem M_ok : ∀ i ∈ Finset.range 175,
    maskSum lsU (getMask i) = i + 87 := by
  intro i hi
  have hi' : i < 175 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 87 ≤ n → n ≤ 261 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 87), ?_⟩
  have h := M_ok (n - 87) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 87 ≤ n → n + 87 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 87 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 87 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (87 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

/-- A concrete instance: `D = {3, 4, 11, 12}`. -/
def D₁ : Finset ℕ := {3, 4, 11, 12}

theorem sigma_D₁ : ∑ d ∈ D₁, (d - 1 : ℚ)⁻¹ = 169 / 165 := by
  unfold D₁; norm_num

theorem B_D₁ : ∑ d ∈ D₁, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 829 / 165 := by
  unfold D₁; norm_num

theorem erdos124_D₁ : ∀ᶠ n in atTop, n ∈ ∑ d ∈ D₁, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_contains (D := D₁) (by decide) (by decide) ?_ ?_
  · rw [sigma_D₁]; norm_num
  · rw [B_D₁, sigma_D₁]; norm_num

end Erdos124.Paper.Base341112
