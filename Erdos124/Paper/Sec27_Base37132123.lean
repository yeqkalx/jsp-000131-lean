import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 13, 21, 23}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 13, 21, 23}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `325` entries for the `10` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·39 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base37132123

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 13, 21, 23}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 39

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (13, 1), (21, 1),
   (23, 1), (3, 3), (7, 2), (3, 4), (13, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (13, 1), (21, 1),
   (23, 1), (3, 3), (7, 2), (3, 4), (13, 2),
   (3, 5), (7, 3), (21, 2), (23, 2), (3, 6),
   (3, 7), (13, 3), (7, 4), (3, 8), (21, 3),
   (23, 3), (7, 5), (3, 9), (13, 4), (3, 10),
   (7, 6), (3, 11), (21, 4), (23, 4), (13, 5),
   (3, 12), (7, 7), (3, 13), (21, 5), (3, 14),
   (13, 6), (7, 8), (23, 5), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 363 + 39 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     38, 23, 26, 39, 28, 27, 44, 29, 49, 45, 76, 30,
     50, 46, 31, 51, 47, 53, 56, 83, 79, 54, 88, 101,
     55, 58, 134, 60, 59, 90, 61, 92, 91, 108, 62, 113,
     109, 63, 94, 114, 110, 95, 115, 111, 117, 120, 168, 150,
     118, 166, 151, 119, 122, 156, 124, 123, 157, 125, 173, 204,
     158, 126, 174, 159]
  , [     127, 175, 181, 184, 211, 207, 182, 216, 229, 183, 186, 277,
     188, 187, 218, 189, 220, 219, 236, 190, 241, 237, 191, 222,
     242, 238, 223, 243, 239, 245, 248, 287, 307, 246, 309, 312,
     247, 250, 310, 252, 251, 311, 253, 390, 316, 315, 254, 317,
     348, 255, 364, 318, 369, 365, 319, 350, 370, 366, 351, 371,
     367, 373, 376, 424]
  , [     406, 374, 422, 407, 375, 378, 412, 380, 379, 413, 381, 429,
     460, 414, 382, 430, 415, 383, 431, 437, 440, 467, 463, 438,
     472, 485, 439, 442, 545, 444, 443, 474, 445, 476, 475, 492,
     446, 497, 493, 447, 478, 498, 494, 479, 499, 495, 501, 504,
     541, 561, 502, 588, 542, 503, 506, 543, 508, 507, 565, 509,
     595, 591, 566, 510]
  , [     613, 567, 511, 646, 572, 571, 602, 573, 604, 603, 620, 574,
     625, 621, 575, 606, 626, 622, 607, 627, 623, 629, 632, 680,
     662, 630, 678, 663, 631, 634, 668, 636, 635, 669, 637, 685,
     716, 670, 638, 686, 671, 639, 687, 693, 696, 723, 719, 694,
     728, 741, 695, 698, 789, 700, 699, 730, 701, 732, 731, 748,
     702, 753, 749, 703]
  , [     734, 754, 750, 735, 755, 751, 757, 760, 799, 819, 758, 821,
     824, 759, 762, 822, 764, 763, 823, 765, 902, 828, 827, 766,
     829, 860, 767, 876, 830, 881, 877, 831, 862, 882, 878, 863,
     883, 879, 885, 888, 936, 918, 886, 934, 919, 887, 890, 924,
     892, 891, 925, 893, 941, 972, 926, 894, 942, 927, 895, 943,
     949, 952, 979, 975]
  , [     950, 984, 997, 951, 954]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 325,
    maskSum lsU (getMask i) = i + 39 := by decide

theorem M_ok : ∀ i ∈ Finset.range 325,
    maskSum lsU (getMask i) = i + 39 := by
  intro i hi
  have hi' : i < 325 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 39 ≤ n → n ≤ 363 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 39), ?_⟩
  have h := M_ok (n - 39) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 39 ≤ n → n + 39 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 39 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 39 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (39 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base37132123
