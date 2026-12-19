import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 12, 13, 22}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 12, 13, 22}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `246` entries for the `10` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·69 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38121322

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 12, 13, 22}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 69

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (12, 1), (13, 1),
   (22, 1), (3, 3), (8, 2), (3, 4), (12, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (12, 1), (13, 1),
   (22, 1), (3, 3), (8, 2), (3, 4), (12, 2),
   (13, 2), (3, 5), (22, 2), (8, 3), (3, 6),
   (12, 3), (3, 7), (13, 3), (8, 4), (3, 8),
   (22, 3), (3, 9), (12, 4), (13, 4), (8, 5),
   (3, 10), (3, 11), (22, 4), (12, 5), (8, 6),
   (13, 5), (3, 12), (3, 13), (8, 7), (12, 6),
   (3, 14), (13, 6), (22, 5), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 314 + 69 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     94, 108, 116, 95, 109, 117, 131, 133, 121, 110, 118, 145,
     111, 119, 124, 135, 123, 125, 139, 141, 149, 260, 126, 153,
     142, 127, 164, 143, 151, 156, 176, 155, 157, 177, 166, 208,
     269, 158, 172, 180, 159, 173, 181, 204, 212, 185, 174, 182,
     283, 175, 183, 188, 214, 187, 189, 215, 220, 240, 219, 190,
     241, 230, 191, 302]
  , [     222, 236, 244, 223, 237, 245, 315, 317, 249, 238, 246, 347,
     239, 247, 252, 319, 251, 253, 364, 372, 351, 365, 254, 387,
     389, 255, 366, 374, 401, 367, 375, 380, 391, 379, 381, 395,
     397, 405, 576, 382, 409, 398, 383, 420, 399, 407, 412, 432,
     411, 413, 433, 422, 464, 542, 414, 428, 436, 415, 429, 437,
     460, 468, 441, 430]
  , [     438, 559, 431, 439, 444, 470, 443, 445, 471, 476, 496, 475,
     446, 497, 486, 447, 606, 478, 492, 500, 479, 493, 501, 645,
     633, 505, 494, 502, 623, 495, 503, 508, 635, 507, 509, 653,
     661, 772, 638, 510, 654, 639, 511, 655, 663, 668, 688, 667,
     669, 689, 678, 720, 781, 670, 684, 692, 671, 685, 693, 716,
     724, 697, 686, 694]
  , [     795, 687, 695, 700, 726, 699, 701, 727, 732, 752, 731, 702,
     753, 742, 703, 814, 734, 748, 756, 735, 749, 757, 827, 829,
     761, 750, 758, 859, 751, 759, 764, 831, 763, 765, 876, 884,
     863, 877, 766, 899, 901, 767, 878, 886, 913, 879, 887, 892,
     903, 891, 893, 907, 909, 917]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 246,
    maskSum lsU (getMask i) = i + 69 := by decide

theorem M_ok : ∀ i ∈ Finset.range 246,
    maskSum lsU (getMask i) = i + 69 := by
  intro i hi
  have hi' : i < 246 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 69 ≤ n → n ≤ 314 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 69), ?_⟩
  have h := M_ok (n - 69) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 69 ≤ n → n + 69 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 69 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 69 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (69 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base38121322
