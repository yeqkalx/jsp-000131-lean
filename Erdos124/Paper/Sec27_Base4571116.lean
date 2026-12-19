import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 7, 11, 16}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 7, 11, 16}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `215` entries for the `10` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·52 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4571116

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 7, 11, 16}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 52

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (7, 1), (11, 1), (4, 2),
   (16, 1), (5, 2), (7, 2), (4, 3), (11, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (7, 1), (11, 1), (4, 2),
   (16, 1), (5, 2), (7, 2), (4, 3), (11, 2),
   (5, 3), (4, 4), (16, 2), (7, 3), (5, 4),
   (4, 5), (11, 3), (7, 4), (5, 5), (4, 6),
   (16, 3), (11, 4), (5, 6), (4, 7), (7, 5),
   (4, 8), (16, 4), (5, 7), (7, 6), (11, 5),
   (4, 9), (5, 8), (7, 7), (4, 10), (16, 5),
   (11, 6), (5, 9), (4, 11), (7, 8), (5, 10)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 266 + 52 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     59, 86, 61, 62, 89, 87, 131, 63, 133, 91, 114, 93,
     94, 135, 115, 140, 95, 118, 146, 141, 121, 119, 147, 124,
     143, 123, 193, 125, 126, 151, 268, 156, 127, 155, 178, 157,
     158, 201, 179, 271, 159, 182, 203, 210, 185, 183, 284, 188,
     283, 187, 214, 189, 190, 217, 215, 287, 191, 331, 219, 242,
     221, 222, 316, 243]
  , [     315, 223, 246, 318, 345, 249, 247, 319, 252, 347, 251, 349,
     253, 254, 371, 396, 351, 255, 402, 397, 377, 375, 403, 380,
     399, 379, 449, 381, 382, 407, 531, 412, 383, 411, 434, 413,
     414, 457, 435, 540, 415, 438, 459, 466, 441, 439, 563, 444,
     543, 443, 470, 445, 446, 473, 471, 572, 447, 571, 475, 498,
     477, 478, 599, 499]
  , [     575, 479, 502, 626, 605, 505, 503, 627, 508, 607, 507, 658,
     509, 510, 631, 659, 636, 511, 635, 705, 637, 638, 663, 780,
     668, 639, 667, 690, 669, 670, 713, 691, 783, 671, 694, 715,
     722, 697, 695, 796, 700, 795, 699, 726, 701, 702, 729, 727,
     799, 703, 843, 731, 754, 733, 734, 828, 755, 827, 735, 758,
     830, 857, 761, 759]
  , [     831, 764, 859, 763, 861, 765, 766, 883, 908, 863, 767, 914,
     909, 889, 887, 915, 892, 911, 891, 961, 893, 894, 919]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 215,
    maskSum lsU (getMask i) = i + 52 := by decide

theorem M_ok : ∀ i ∈ Finset.range 215,
    maskSum lsU (getMask i) = i + 52 := by
  intro i hi
  have hi' : i < 215 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 52 ≤ n → n ≤ 266 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base4571116
