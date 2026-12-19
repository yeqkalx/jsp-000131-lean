import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 11, 12, 13, 15}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 11, 12, 13, 15}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `181` entries for the `10` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·128 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base311121315

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 11, 12, 13, 15}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 128

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (11, 1), (12, 1), (13, 1),
   (15, 1), (3, 3), (3, 4), (11, 2), (12, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (11, 1), (12, 1), (13, 1),
   (15, 1), (3, 3), (3, 4), (11, 2), (12, 2),
   (13, 2), (15, 2), (3, 5), (3, 6), (11, 3),
   (12, 3), (3, 7), (13, 3), (15, 3), (3, 8),
   (11, 4), (3, 9), (12, 4), (13, 4), (15, 4),
   (3, 10), (11, 5), (3, 11), (12, 5), (13, 5),
   (3, 12), (15, 5), (3, 13), (11, 6), (12, 6),
   (3, 14), (13, 6), (15, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 308 + 128 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     174, 159, 186, 175, 183, 187, 205, 189, 217, 229, 233, 241,
     206, 190, 218, 207, 191, 219, 231, 221, 243, 237, 245, 249,
     305, 222, 278, 238, 223, 250, 239, 247, 251, 307, 253, 309,
     313, 522, 286, 519, 254, 287, 314, 255, 311, 315, 333, 317,
     345, 357, 361, 369, 334, 318, 346, 335, 319, 347, 359, 349,
     371, 365, 373, 377]
  , [     543, 350, 559, 366, 351, 378, 367, 375, 379, 617, 381, 590,
     574, 385, 591, 575, 382, 615, 605, 383, 621, 388, 387, 400,
     389, 393, 401, 607, 417, 623, 390, 394, 402, 391, 395, 403,
     397, 405, 409, 421, 425, 433, 398, 406, 410, 399, 407, 411,
     423, 413, 435, 429, 437, 441, 650, 414, 647, 430, 415, 442,
     431, 439, 443, 461]
  , [     445, 473, 485, 489, 497, 462, 446, 474, 463, 447, 475, 487,
     477, 499, 493, 501, 505, 671, 478, 687, 494, 479, 506, 495,
     503, 507, 745, 509, 718, 702, 730, 719, 703, 510, 743, 733,
     511, 749, 757, 761, 817, 734, 790, 750, 735, 762, 751, 759,
     763, 819, 765, 821, 825]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 181,
    maskSum lsU (getMask i) = i + 128 := by decide

theorem M_ok : ∀ i ∈ Finset.range 181,
    maskSum lsU (getMask i) = i + 128 := by
  intro i hi
  have hi' : i < 181 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 128 ≤ n → n ≤ 308 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 128), ?_⟩
  have h := M_ok (n - 128) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 128 ≤ n → n + 128 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 128 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 128 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (128 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base311121315
