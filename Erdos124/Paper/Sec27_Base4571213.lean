import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 7, 12, 13}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 7, 12, 13}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `217` entries for the `10` smallest labels of the row; the remaining
`31` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·52 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4571213

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 7, 12, 13}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 52

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (7, 1), (12, 1), (13, 1),
   (4, 2), (5, 2), (7, 2), (4, 3), (5, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (7, 1), (12, 1), (13, 1),
   (4, 2), (5, 2), (7, 2), (4, 3), (5, 3),
   (12, 2), (13, 2), (4, 4), (7, 3), (5, 4),
   (4, 5), (12, 3), (13, 3), (7, 4), (5, 5),
   (4, 6), (5, 6), (4, 7), (7, 5), (12, 4),
   (13, 4), (4, 8), (5, 7), (7, 6), (12, 5),
   (4, 9), (13, 5), (5, 8), (7, 7), (4, 10),
   (5, 9), (12, 6), (4, 11), (13, 6), (7, 8),
   (5, 10)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 268 + 52 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     61, 62, 87, 90, 132, 63, 106, 91, 108, 93, 94, 115,
     109, 110, 95, 146, 140, 111, 119, 122, 141, 124, 150, 123,
     165, 125, 126, 154, 263, 156, 127, 155, 172, 157, 158, 179,
     173, 174, 159, 202, 210, 175, 183, 186, 211, 188, 206, 187,
     285, 189, 190, 215, 218, 287, 191, 234, 219, 236, 221, 222,
     243, 237, 238, 223]
  , [     317, 318, 239, 247, 250, 319, 252, 347, 251, 349, 253, 254,
     365, 366, 351, 255, 396, 367, 375, 378, 397, 380, 406, 379,
     421, 381, 382, 410, 524, 412, 383, 411, 428, 413, 414, 435,
     429, 430, 415, 458, 466, 431, 439, 442, 467, 444, 462, 443,
     557, 445, 446, 471, 474, 559, 447, 490, 475, 492, 477, 478,
     499, 493, 494, 479]
  , [     602, 644, 495, 503, 506, 620, 508, 606, 507, 621, 509, 510,
     658, 652, 623, 511, 634, 653, 636, 662, 635, 677, 637, 638,
     666, 775, 668, 639, 667, 684, 669, 670, 691, 685, 686, 671,
     714, 722, 687, 695, 698, 723, 700, 718, 699, 797, 701, 702,
     727, 730, 799, 703, 746, 731, 748, 733, 734, 755, 749, 750,
     735, 829, 830, 751]
  , [     759, 762, 831, 764, 859, 763, 861, 765, 766, 877, 878, 863,
     767, 908, 879, 887, 890, 909, 892, 918, 891, 933, 893, 894,
     922]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 217,
    maskSum lsU (getMask i) = i + 52 := by decide

theorem M_ok : ∀ i ∈ Finset.range 217,
    maskSum lsU (getMask i) = i + 52 := by
  intro i hi
  have hi' : i < 217 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 52 ≤ n → n ≤ 268 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 52), ?_⟩
  have h := M_ok (n - 52) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 52 ≤ n → n + 52 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 52 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 52 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (52 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4571213
