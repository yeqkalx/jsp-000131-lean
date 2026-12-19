import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 12, 15, 21}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 12, 15, 21}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `243` entries for the `10` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·71 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38121521

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 12, 15, 21}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 71

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (12, 1), (15, 1),
   (21, 1), (3, 3), (8, 2), (3, 4), (12, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (12, 1), (15, 1),
   (21, 1), (3, 3), (8, 2), (3, 4), (12, 2),
   (15, 2), (3, 5), (21, 2), (8, 3), (3, 6),
   (12, 3), (3, 7), (15, 3), (8, 4), (3, 8),
   (21, 3), (3, 9), (12, 4), (8, 5), (15, 4),
   (3, 10), (3, 11), (21, 4), (12, 5), (8, 6),
   (3, 12), (15, 5), (3, 13), (8, 7), (12, 6),
   (21, 5), (3, 14), (15, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 313 + 71 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     94, 109, 132, 95, 117, 133, 110, 121, 137, 111, 134, 145,
     119, 124, 140, 123, 125, 141, 258, 147, 149, 126, 142, 153,
     127, 143, 165, 262, 151, 156, 263, 155, 157, 267, 167, 172,
     275, 158, 173, 270, 159, 181, 271, 174, 185, 279, 175, 213,
     283, 183, 188, 295, 187, 189, 286, 215, 220, 287, 190, 221,
     302, 191, 236, 303]
  , [     222, 237, 311, 223, 245, 315, 238, 249, 343, 239, 384, 318,
     247, 252, 319, 251, 253, 350, 365, 388, 351, 254, 389, 366,
     255, 393, 367, 390, 401, 375, 380, 396, 379, 381, 397, 531,
     403, 405, 382, 398, 409, 383, 399, 421, 535, 407, 412, 539,
     411, 413, 551, 423, 428, 542, 414, 429, 543, 415, 437, 558,
     430, 441, 559, 431]
  , [     469, 567, 439, 444, 571, 443, 445, 599, 471, 476, 574, 446,
     477, 575, 447, 492, 606, 478, 493, 607, 479, 501, 622, 494,
     505, 623, 495, 657, 631, 503, 508, 635, 507, 509, 770, 659,
     661, 638, 510, 665, 639, 511, 677, 774, 663, 668, 775, 667,
     669, 779, 679, 684, 787, 670, 685, 782, 671, 693, 783, 686,
     697, 791, 687, 725]
  , [     795, 695, 700, 807, 699, 701, 798, 727, 732, 799, 702, 733,
     814, 703, 748, 815, 734, 749, 823, 735, 757, 827, 750, 761,
     855, 751, 896, 830, 759, 764, 831, 763, 765, 862, 877, 900,
     863, 766, 901, 878, 767, 905, 879, 902, 913, 887, 892, 908,
     891, 893, 909]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 243,
    maskSum lsU (getMask i) = i + 71 := by decide

theorem M_ok : ∀ i ∈ Finset.range 243,
    maskSum lsU (getMask i) = i + 71 := by
  intro i hi
  have hi' : i < 243 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 71 ≤ n → n ≤ 313 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 71), ?_⟩
  have h := M_ok (n - 71) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 71 ≤ n → n + 71 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 71 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 71 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (71 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base38121521
