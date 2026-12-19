import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 7, 9, 10, 12}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 7, 9, 10, 12}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `217` entries for the `10` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·68 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4791012

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 7, 9, 10, 12}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 68

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (7, 1), (9, 1), (10, 1), (12, 1),
   (4, 2), (7, 2), (4, 3), (9, 2), (10, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (7, 1), (9, 1), (10, 1), (12, 1),
   (4, 2), (7, 2), (4, 3), (9, 2), (10, 2),
   (12, 2), (4, 4), (7, 3), (9, 3), (10, 3),
   (4, 5), (12, 3), (7, 4), (4, 6), (9, 4),
   (10, 4), (4, 7), (7, 5), (12, 4), (9, 5),
   (4, 8), (10, 5), (7, 6), (12, 5), (4, 9),
   (9, 6), (7, 7), (10, 6), (4, 10), (12, 6),
   (4, 11), (9, 7), (7, 8), (10, 7)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 284 + 68 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     76, 71, 75, 88, 77, 132, 85, 78, 99, 86, 90, 79,
     92, 87, 91, 140, 93, 103, 107, 94, 109, 149, 117, 95,
     150, 118, 122, 111, 124, 119, 123, 157, 125, 171, 158, 126,
     269, 181, 159, 127, 182, 186, 175, 188, 183, 187, 283, 189,
     285, 193, 190, 286, 194, 523, 191, 200, 195, 208, 197, 201,
     316, 198, 202, 540]
  , [     204, 199, 203, 216, 205, 322, 213, 206, 227, 214, 218, 207,
     220, 215, 219, 330, 221, 231, 235, 222, 237, 333, 245, 223,
     334, 246, 250, 239, 252, 247, 251, 347, 253, 349, 359, 254,
     350, 365, 405, 255, 351, 406, 374, 378, 367, 380, 375, 379,
     413, 381, 427, 414, 382, 615, 437, 415, 383, 438, 442, 431,
     444, 439, 443, 623]
  , [     445, 631, 449, 446, 637, 450, 670, 447, 456, 451, 464, 453,
     457, 698, 454, 458, 695, 460, 455, 459, 472, 461, 702, 469,
     462, 483, 470, 474, 463, 476, 471, 475, 828, 477, 487, 491,
     478, 493, 715, 501, 479, 834, 502, 506, 495, 508, 503, 507,
     732, 509, 731, 842, 510, 743, 747, 734, 511, 845, 757, 735,
     846, 758, 762, 751]
  , [     764, 759, 763, 859, 765, 861, 871, 766, 862, 877, 917, 767,
     863, 918, 886, 890, 879, 892, 887, 891, 925, 893, 939, 926,
     894]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 217,
    maskSum lsU (getMask i) = i + 68 := by decide

theorem M_ok : ∀ i ∈ Finset.range 217,
    maskSum lsU (getMask i) = i + 68 := by
  intro i hi
  have hi' : i < 217 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 68 ≤ n → n ≤ 284 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 68), ?_⟩
  have h := M_ok (n - 68) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 68 ≤ n → n + 68 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 68 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 68 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (68 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4791012
