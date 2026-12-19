import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {5, 6, 10, 13, 14}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {5, 6, 10, 13, 14}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `250` entries for the `10` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·127 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base56101314

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {5, 6, 10, 13, 14}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 127

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (5, 1), (6, 1), (10, 1), (13, 1), (14, 1),
   (5, 2), (6, 2), (10, 2), (5, 3), (13, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (5, 1), (6, 1), (10, 1), (13, 1), (14, 1),
   (5, 2), (6, 2), (10, 2), (5, 3), (13, 2),
   (14, 2), (6, 3), (5, 4), (10, 3), (6, 4),
   (13, 3), (14, 3), (5, 5), (6, 5), (10, 4),
   (5, 6), (13, 4), (14, 4), (6, 6), (5, 7),
   (10, 5), (6, 7), (13, 5), (5, 8), (14, 5),
   (10, 6), (6, 8), (5, 9), (13, 6), (14, 6),
   (5, 10), (10, 7), (6, 9)]

theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide

theorem D₀_nonempty : D₀.Nonempty := by decide

theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ 11 := by decide

theorem bound_Y : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < Y → p.2 < 11 := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ 11 ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)
  have := pow_ge p.1 h1
  unfold labelWeight at h3
  omega

theorem labelsBelow_Y : labelsBelow D₀ 1 Y =
    (D₀ ×ˢ Finset.range 11).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < Y) :=
  labelsBelow_eq_of_range bound_Y (by decide)

theorem labelsBelow_eq : labelsBelow D₀ 1 Y = lsAll.toFinset := by
  rw [labelsBelow_Y]; decide

theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ 1 Y := by
  rw [labelsBelow_eq]; decide

theorem lsU_nodup : lsU.Nodup := by decide

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 376 + 127 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     152, 141, 142, 150, 162, 153, 154, 143, 151, 163, 156, 155,
     176, 165, 166, 157, 158, 170, 178, 167, 195, 159, 171, 179,
     197, 184, 173, 174, 182, 210, 185, 186, 175, 183, 211, 188,
     187, 205, 206, 214, 189, 190, 218, 207, 215, 227, 191, 219,
     240, 229, 230, 221, 222, 234, 242, 231, 314, 223, 235, 243,
     316, 248, 237, 238]
  , [     246, 317, 249, 250, 239, 247, 355, 252, 251, 368, 357, 358,
     253, 254, 362, 370, 359, 560, 255, 363, 371, 542, 376, 365,
     366, 374, 543, 377, 378, 367, 375, 557, 380, 379, 384, 569,
     570, 381, 382, 385, 386, 571, 589, 383, 388, 387, 574, 392,
     400, 389, 390, 575, 393, 394, 402, 391, 605, 396, 395, 403,
     615, 408, 397, 398]
  , [     406, 418, 409, 410, 399, 407, 419, 412, 411, 432, 421, 422,
     413, 414, 426, 434, 423, 451, 415, 427, 435, 453, 440, 429,
     430, 438, 466, 441, 442, 431, 439, 467, 444, 443, 461, 462,
     470, 445, 446, 474, 463, 471, 483, 447, 475, 496, 485, 486,
     477, 478, 490, 498, 487, 688, 479, 491, 499, 670, 504, 493,
     494, 502, 671, 505]
  , [     506, 495, 503, 685, 508, 507, 722, 697, 698, 509, 510, 723,
     700, 699, 717, 511, 726, 701, 702, 730, 719, 727, 739, 703,
     731, 752, 741, 742, 733, 734, 746, 754, 743, 826, 735, 747,
     755, 828, 760, 749, 750, 758, 829, 761, 762, 751, 759, 867,
     764, 763, 880, 869, 870, 765, 766, 874, 882, 871]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 250,
    maskSum lsU (getMask i) = i + 127 := by decide

theorem M_ok : ∀ i ∈ Finset.range 250,
    maskSum lsU (getMask i) = i + 127 := by
  intro i hi
  have hi' : i < 250 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 127 ≤ n → n ≤ 376 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 127), ?_⟩
  have h := M_ok (n - 127) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 127 ≤ n → n + 127 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 127 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 127 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (127 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base56101314
