import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 8, 12}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 8, 12}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `279` entries for the `10` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·63 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base37812

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 8, 12}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 63

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (8, 1), (3, 2), (12, 1),
   (3, 3), (7, 2), (8, 2), (3, 4), (12, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (8, 1), (3, 2), (12, 1),
   (3, 3), (7, 2), (8, 2), (3, 4), (12, 2),
   (3, 5), (7, 3), (8, 3), (3, 6), (12, 3),
   (3, 7), (7, 4), (8, 4), (3, 8), (7, 5),
   (3, 9), (12, 4), (8, 5), (3, 10), (7, 6),
   (3, 11), (12, 5), (8, 6), (3, 12), (7, 7),
   (3, 13), (8, 7), (12, 6), (3, 14), (7, 8),
   (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 341 + 63 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     62, 70, 74, 63, 71, 75, 77, 88, 83, 85, 78, 131,
     133, 79, 90, 92, 87, 91, 93, 135, 98, 100, 94, 99,
     101, 95, 260, 264, 102, 106, 108, 103, 107, 109, 120, 115,
     117, 110, 163, 165, 111, 122, 124, 119, 123, 125, 167, 171,
     173, 126, 179, 181, 127, 193, 286, 175, 186, 188, 183, 187,
     189, 197, 201, 295]
  , [     190, 198, 202, 191, 199, 203, 205, 216, 211, 213, 206, 311,
     315, 207, 218, 220, 215, 219, 221, 330, 226, 228, 222, 227,
     229, 223, 341, 334, 230, 234, 236, 231, 235, 237, 248, 243,
     245, 238, 356, 350, 239, 250, 252, 247, 251, 253, 362, 364,
     359, 254, 365, 376, 255, 373, 366, 419, 421, 367, 378, 380,
     375, 379, 381, 423]
  , [     427, 429, 382, 435, 437, 383, 449, 559, 431, 442, 444, 439,
     443, 445, 453, 457, 574, 446, 454, 458, 447, 455, 459, 461,
     472, 467, 469, 462, 645, 591, 463, 474, 476, 471, 475, 477,
     610, 482, 484, 478, 483, 485, 479, 776, 614, 486, 490, 492,
     487, 491, 493, 504, 499, 501, 494, 677, 623, 495, 506, 508,
     503, 507, 509, 683]
  , [     685, 638, 510, 693, 639, 511, 798, 687, 698, 700, 695, 699,
     701, 709, 713, 807, 702, 710, 714, 703, 711, 715, 717, 728,
     723, 725, 718, 823, 827, 719, 730, 732, 727, 731, 733, 842,
     738, 740, 734, 739, 741, 735, 853, 846, 742, 746, 748, 743,
     747, 749, 760, 755, 757, 750, 868, 862, 751, 762, 764, 759,
     763, 765, 874, 876]
  , [     871, 766, 877, 888, 767, 885, 878, 931, 933, 879, 890, 892,
     887, 891, 893, 935, 939, 941, 894, 947, 949, 895, 961]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 279,
    maskSum lsU (getMask i) = i + 63 := by decide

theorem M_ok : ∀ i ∈ Finset.range 279,
    maskSum lsU (getMask i) = i + 63 := by
  intro i hi
  have hi' : i < 279 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 63 ≤ n → n ≤ 341 → ∃ m, maskSum lsU m = n := by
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
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base37812
