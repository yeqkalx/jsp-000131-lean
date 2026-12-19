import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 12, 26, 29}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 12, 26, 29}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `268` entries for the `10` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·53 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base36122629

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 12, 26, 29}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 53

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (12, 1), (26, 1),
   (3, 3), (29, 1), (6, 2), (3, 4), (12, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (12, 1), (26, 1),
   (3, 3), (29, 1), (6, 2), (3, 4), (12, 2),
   (6, 3), (3, 5), (26, 2), (3, 6), (29, 2),
   (6, 4), (12, 3), (3, 7), (3, 8), (6, 5),
   (26, 3), (3, 9), (12, 4), (29, 3), (6, 6),
   (3, 10), (3, 11), (12, 5), (6, 7), (26, 4),
   (3, 12), (29, 4), (3, 13), (6, 8), (12, 6),
   (3, 14), (6, 9), (26, 5), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 320 + 53 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     30, 46, 80, 31, 47, 81, 50, 141, 82, 51, 142, 83,
     53, 143, 85, 54, 162, 86, 55, 163, 87, 59, 165, 91,
     61, 166, 93, 62, 167, 94, 63, 171, 95, 111, 173, 114,
     158, 174, 115, 159, 175, 117, 178, 262, 118, 179, 263, 119,
     181, 267, 123, 182, 269, 125, 183, 270, 126, 187, 271, 127,
     189, 290, 221, 190]
  , [     291, 222, 191, 293, 223, 239, 294, 242, 279, 295, 243, 283,
     299, 245, 285, 301, 246, 286, 302, 247, 287, 303, 251, 306,
     397, 253, 307, 398, 254, 309, 399, 255, 310, 418, 342, 311,
     419, 343, 315, 421, 347, 317, 422, 349, 318, 423, 350, 319,
     427, 351, 367, 429, 370, 414, 430, 371, 415, 431, 373, 434,
     546, 374, 435, 547]
  , [     375, 437, 549, 379, 438, 550, 381, 439, 551, 382, 443, 555,
     383, 445, 557, 477, 446, 558, 478, 447, 559, 479, 495, 653,
     498, 563, 654, 499, 565, 655, 501, 566, 674, 502, 567, 675,
     503, 571, 677, 507, 573, 678, 509, 574, 679, 510, 575, 683,
     511, 623, 685, 626, 670, 686, 627, 671, 687, 629, 690, 774,
     630, 691, 775, 631]
  , [     693, 779, 635, 694, 781, 637, 695, 782, 638, 699, 783, 639,
     701, 802, 733, 702, 803, 734, 703, 805, 735, 751, 806, 754,
     791, 807, 755, 795, 811, 757, 797, 813, 758, 798, 814, 759,
     799, 815, 763, 818, 909, 765, 819, 910, 766, 821, 911, 767,
     822, 930, 854, 823, 931, 855, 827, 933, 859, 829, 934, 861,
     830, 935, 862, 831]
  , [     939, 863, 879, 941, 882, 926, 942, 883, 927, 943, 885, 946]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 268,
    maskSum lsU (getMask i) = i + 53 := by decide

theorem M_ok : ∀ i ∈ Finset.range 268,
    maskSum lsU (getMask i) = i + 53 := by
  intro i hi
  have hi' : i < 268 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 53 ≤ n → n ≤ 320 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 53), ?_⟩
  have h := M_ok (n - 53) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 53 ≤ n → n + 53 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 53 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 53 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (53 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base36122629
