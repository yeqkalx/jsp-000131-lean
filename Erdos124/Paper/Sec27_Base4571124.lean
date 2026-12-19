import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 7, 11, 24}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 7, 11, 24}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `193` entries for the `10` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·67 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4571124

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 7, 11, 24}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 67

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (7, 1), (11, 1), (4, 2),
   (24, 1), (5, 2), (7, 2), (4, 3), (11, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (7, 1), (11, 1), (4, 2),
   (24, 1), (5, 2), (7, 2), (4, 3), (11, 2),
   (5, 3), (4, 4), (7, 3), (24, 2), (5, 4),
   (4, 5), (11, 3), (7, 4), (5, 5), (4, 6),
   (24, 3), (11, 4), (5, 6), (4, 7), (7, 5),
   (4, 8), (5, 7), (7, 6), (11, 5), (4, 9),
   (24, 4), (5, 8), (7, 7), (4, 10), (11, 6),
   (5, 9), (4, 11), (7, 8), (24, 5), (5, 10)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 259 + 67 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     63, 95, 107, 114, 109, 110, 160, 115, 261, 111, 118, 162,
     194, 121, 119, 163, 124, 165, 123, 198, 125, 126, 167, 199,
     172, 127, 171, 178, 173, 174, 206, 179, 211, 175, 182, 214,
     226, 185, 183, 215, 188, 220, 187, 219, 189, 190, 222, 231,
     303, 191, 223, 235, 242, 237, 238, 316, 243, 315, 239, 246,
     318, 350, 249, 247]
  , [     319, 252, 363, 251, 365, 253, 254, 371, 524, 367, 255, 418,
     450, 377, 375, 419, 380, 421, 379, 454, 381, 382, 423, 455,
     428, 383, 427, 434, 429, 430, 462, 435, 467, 431, 438, 470,
     482, 441, 439, 471, 444, 476, 443, 475, 445, 446, 478, 487,
     572, 447, 479, 491, 498, 493, 494, 615, 499, 575, 495, 502,
     626, 621, 505, 503]
  , [     627, 508, 623, 507, 674, 509, 510, 631, 675, 636, 511, 635,
     710, 637, 638, 679, 711, 684, 639, 683, 690, 685, 686, 718,
     691, 723, 687, 694, 726, 738, 697, 695, 727, 700, 732, 699,
     731, 701, 702, 734, 743, 815, 703, 735, 747, 754, 749, 750,
     828, 755, 827, 751, 758, 830, 862, 761, 759, 831, 764, 875,
     763, 877, 765, 766]
  , [     883]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 193,
    maskSum lsU (getMask i) = i + 67 := by decide

theorem M_ok : ∀ i ∈ Finset.range 193,
    maskSum lsU (getMask i) = i + 67 := by
  intro i hi
  have hi' : i < 193 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 67 ≤ n → n ≤ 259 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 67), ?_⟩
  have h := M_ok (n - 67) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 67 ≤ n → n + 67 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 67 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 67 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (67 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4571124
