import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 8, 9, 10, 12}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 8, 9, 10, 12}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `209` entries for the `10` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·80 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4891012

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 8, 9, 10, 12}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 80

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (8, 1), (9, 1), (10, 1), (12, 1),
   (4, 2), (4, 3), (8, 2), (9, 2), (10, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (8, 1), (9, 1), (10, 1), (12, 1),
   (4, 2), (4, 3), (8, 2), (9, 2), (10, 2),
   (12, 2), (4, 4), (8, 3), (9, 3), (10, 3),
   (4, 5), (12, 3), (4, 6), (8, 4), (9, 4),
   (10, 4), (4, 7), (12, 4), (8, 5), (9, 5),
   (4, 8), (10, 5), (12, 5), (4, 9), (8, 6),
   (9, 6), (10, 6), (4, 10), (8, 7), (12, 6),
   (4, 11), (9, 7), (10, 7)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 288 + 80 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     81, 70, 74, 76, 82, 71, 75, 77, 83, 85, 89, 78,
     99, 86, 90, 79, 113, 87, 91, 93, 114, 103, 107, 94,
     115, 117, 121, 95, 270, 118, 122, 111, 271, 119, 123, 125,
     285, 306, 295, 126, 286, 307, 309, 127, 287, 533, 310, 314,
     192, 534, 311, 315, 193, 535, 539, 541, 194, 196, 200, 542,
     195, 197, 201, 543]
  , [     209, 198, 202, 204, 210, 199, 203, 205, 211, 213, 217, 206,
     227, 214, 218, 207, 241, 215, 219, 221, 242, 231, 235, 222,
     243, 245, 249, 223, 334, 246, 250, 239, 335, 247, 251, 253,
     349, 370, 359, 254, 350, 371, 373, 255, 351, 597, 374, 378,
     367, 598, 375, 379, 381, 599, 603, 605, 382, 615, 619, 606,
     383, 629, 633, 607]
  , [     782, 448, 634, 623, 783, 449, 635, 637, 797, 450, 452, 456,
     798, 451, 453, 457, 799, 465, 454, 458, 460, 466, 455, 459,
     461, 467, 469, 473, 462, 483, 470, 474, 463, 497, 471, 475,
     477, 498, 487, 491, 478, 499, 501, 505, 479, 725, 502, 506,
     495, 726, 503, 507, 509, 727, 731, 733, 510, 743, 747, 734,
     511, 757, 761, 735]
  , [     846, 758, 762, 751, 847, 759, 763, 765, 861, 882, 871, 766,
     862, 883, 885, 767, 863]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 209,
    maskSum lsU (getMask i) = i + 80 := by decide

theorem M_ok : ∀ i ∈ Finset.range 209,
    maskSum lsU (getMask i) = i + 80 := by
  intro i hi
  have hi' : i < 209 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 80 ≤ n → n ≤ 288 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 80), ?_⟩
  have h := M_ok (n - 80) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 80 ≤ n → n + 80 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 80 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 80 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (80 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4891012
