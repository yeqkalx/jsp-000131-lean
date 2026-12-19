import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 7, 8, 10, 12}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 7, 8, 10, 12}` and the cutoff `k = 1` at the cap `Y = 67108864`.  The seed certificate is a
mask table with `209` entries for the `10` smallest labels of the row; the remaining
`33` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·63 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4781012

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 7, 8, 10, 12}

/-- The cap. -/
def Y : ℕ := 67108864

/-- The edge of the seed interval. -/
def E : ℕ := 63

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (7, 1), (8, 1), (10, 1), (12, 1),
   (4, 2), (7, 2), (4, 3), (8, 2), (10, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (7, 1), (8, 1), (10, 1), (12, 1),
   (4, 2), (7, 2), (4, 3), (8, 2), (10, 2),
   (12, 2), (4, 4), (7, 3), (8, 3), (10, 3),
   (4, 5), (12, 3), (7, 4), (4, 6), (8, 4),
   (10, 4), (4, 7), (7, 5), (12, 4), (8, 5),
   (4, 8), (10, 5), (7, 6), (12, 5), (4, 9),
   (8, 6), (7, 7), (10, 6), (4, 10), (8, 7),
   (12, 6), (4, 11), (7, 8), (10, 7), (4, 12),
   (8, 8), (12, 7), (7, 9)]

theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide

theorem D₀_nonempty : D₀.Nonempty := by decide

theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ 13 := by decide

theorem bound_Y : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < Y → p.2 < 13 := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ 13 ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)
  have := pow_ge p.1 h1
  unfold labelWeight at h3
  omega

theorem labelsBelow_Y : labelsBelow D₀ 1 Y =
    (D₀ ×ˢ Finset.range 13).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < Y) :=
  labelsBelow_eq_of_range bound_Y (by decide)

theorem labelsBelow_eq : labelsBelow D₀ 1 Y = lsAll.toFinset := by
  rw [labelsBelow_Y]; decide

theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ 1 Y := by
  rw [labelsBelow_eq]; decide

theorem lsU_nodup : lsU.Nodup := by decide

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 271 + 63 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     73, 70, 81, 74, 76, 71, 84, 75, 77, 83, 85, 78,
     89, 86, 101, 79, 92, 87, 113, 91, 93, 103, 116, 94,
     109, 115, 117, 95, 121, 118, 143, 111, 124, 119, 155, 123,
     125, 180, 158, 126, 179, 181, 159, 127, 182, 516, 175, 188,
     183, 517, 187, 189, 518, 529, 190, 524, 519, 194, 191, 525,
     200, 195, 197, 537]
  , [     201, 198, 209, 202, 204, 199, 212, 203, 205, 211, 213, 206,
     217, 214, 229, 207, 220, 215, 241, 219, 221, 231, 244, 222,
     237, 243, 245, 223, 249, 246, 399, 239, 252, 247, 411, 251,
     253, 436, 414, 254, 435, 437, 415, 255, 438, 595, 431, 444,
     439, 598, 443, 445, 604, 599, 446, 603, 605, 450, 447, 606,
     456, 451, 453, 607]
  , [     457, 454, 465, 458, 460, 455, 468, 459, 461, 467, 469, 462,
     473, 470, 485, 463, 476, 471, 497, 475, 477, 487, 500, 478,
     493, 499, 501, 479, 505, 502, 703, 495, 508, 503, 709, 507,
     509, 710, 721, 510, 716, 711, 724, 511, 717, 723, 725, 718,
     729, 726, 741, 719, 732, 727, 753, 731, 733, 743, 756, 734,
     749, 755, 757, 735]
  , [     761, 758, 911, 751, 764, 759, 923, 763, 765, 948, 926, 766,
     947, 949, 927, 767, 950]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 209,
    maskSum lsU (getMask i) = i + 63 := by decide

theorem M_ok : ∀ i ∈ Finset.range 209,
    maskSum lsU (getMask i) = i + 63 := by
  intro i hi
  have hi' : i < 209 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 63 ≤ n → n ≤ 271 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 63), ?_⟩
  have h := M_ok (n - 63) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 63 ≤ n → n + 63 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 63 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 63 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (63 : ℚ) - 1 ≤
      (67108864 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4781012
