import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 9, 10, 18}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 9, 10, 18}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `179` entries for the `10` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·77 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4591018

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 9, 10, 18}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 77

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (9, 1), (10, 1), (4, 2),
   (18, 1), (5, 2), (4, 3), (9, 2), (10, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (9, 1), (10, 1), (4, 2),
   (18, 1), (5, 2), (4, 3), (9, 2), (10, 2),
   (5, 3), (4, 4), (18, 2), (5, 4), (9, 3),
   (10, 3), (4, 5), (5, 5), (4, 6), (18, 3),
   (9, 4), (10, 4), (5, 6), (4, 7), (9, 5),
   (4, 8), (5, 7), (10, 5), (18, 4), (4, 9),
   (5, 8), (9, 6), (10, 6), (4, 10), (18, 5),
   (5, 9), (4, 11), (9, 7), (5, 10), (10, 7)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 255 + 77 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     119, 123, 138, 144, 256, 125, 126, 145, 146, 161, 127, 142,
     147, 152, 163, 143, 149, 150, 154, 166, 170, 151, 155, 167,
     171, 177, 157, 158, 173, 174, 179, 159, 209, 175, 181, 182,
     186, 211, 216, 183, 187, 213, 214, 218, 189, 190, 215, 219,
     231, 191, 241, 221, 222, 237, 238, 243, 223, 315, 239, 245,
     246, 250, 318, 343]
  , [     247, 251, 319, 369, 349, 253, 254, 366, 371, 351, 255, 367,
     373, 374, 378, 602, 573, 375, 379, 394, 400, 575, 381, 382,
     401, 402, 417, 383, 398, 403, 408, 419, 399, 405, 406, 410,
     422, 426, 407, 411, 423, 427, 433, 413, 414, 429, 430, 435,
     415, 465, 431, 437, 438, 442, 467, 472, 439, 443, 469, 470,
     474, 445, 446, 471]
  , [     475, 487, 447, 497, 477, 478, 493, 494, 499, 479, 728, 495,
     501, 502, 506, 730, 701, 503, 507, 731, 743, 703, 509, 510,
     734, 749, 750, 511, 735, 827, 751, 757, 758, 762, 830, 855,
     759, 763, 831, 881, 861, 765, 766, 878, 883, 863, 767, 879,
     885, 886, 890]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 179,
    maskSum lsU (getMask i) = i + 77 := by decide

theorem M_ok : ∀ i ∈ Finset.range 179,
    maskSum lsU (getMask i) = i + 77 := by
  intro i hi
  have hi' : i < 179 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 77 ≤ n → n ≤ 255 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 77), ?_⟩
  have h := M_ok (n - 77) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 77 ≤ n → n + 77 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 77 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 77 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (77 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4591018
