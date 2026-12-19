import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 9, 10, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 9, 10, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `180` entries for the `10` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·77 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4591019

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 9, 10, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 77

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (9, 1), (10, 1), (4, 2),
   (19, 1), (5, 2), (4, 3), (9, 2), (10, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (9, 1), (10, 1), (4, 2),
   (19, 1), (5, 2), (4, 3), (9, 2), (10, 2),
   (5, 3), (4, 4), (19, 2), (5, 4), (9, 3),
   (10, 3), (4, 5), (5, 5), (4, 6), (9, 4),
   (19, 3), (10, 4), (5, 6), (4, 7), (9, 5),
   (4, 8), (5, 7), (10, 5), (19, 4), (4, 9),
   (5, 8), (9, 6), (10, 6), (4, 10), (5, 9),
   (19, 5), (4, 11), (9, 7), (5, 10), (10, 7)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 256 + 77 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     133, 119, 123, 144, 256, 135, 125, 126, 146, 258, 141, 127,
     147, 152, 264, 143, 149, 150, 154, 165, 166, 151, 155, 267,
     167, 171, 157, 158, 208, 173, 174, 159, 184, 210, 175, 181,
     182, 186, 216, 283, 183, 187, 214, 218, 229, 189, 190, 219,
     287, 231, 191, 221, 222, 310, 237, 238, 223, 248, 315, 239,
     245, 246, 250, 318]
  , [     347, 247, 251, 319, 349, 350, 253, 254, 366, 351, 376, 255,
     367, 373, 374, 378, 613, 389, 375, 379, 400, 615, 391, 381,
     382, 402, 621, 397, 383, 403, 408, 623, 399, 405, 406, 410,
     421, 422, 407, 411, 768, 423, 427, 413, 414, 464, 429, 430,
     415, 440, 466, 431, 437, 438, 442, 472, 678, 439, 443, 470,
     474, 485, 445, 446]
  , [     475, 685, 487, 447, 477, 478, 687, 493, 494, 479, 504, 795,
     495, 501, 502, 506, 741, 701, 503, 507, 799, 743, 703, 509,
     510, 822, 749, 750, 511, 760, 827, 751, 757, 758, 762, 830,
     859, 759, 763, 831, 861, 862, 765, 766, 878, 863, 888, 767,
     879, 885, 886, 890]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 180,
    maskSum lsU (getMask i) = i + 77 := by decide

theorem M_ok : ∀ i ∈ Finset.range 180,
    maskSum lsU (getMask i) = i + 77 := by
  intro i hi
  have hi' : i < 180 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 77 ≤ n → n ≤ 256 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base4591019
