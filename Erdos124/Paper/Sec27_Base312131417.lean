import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 12, 13, 14, 17}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 12, 13, 14, 17}` and the cutoff `k = 1` at the cap `Y = 268435456`.  The seed certificate is a
mask table with `288` entries for the `10` smallest labels of the row; the remaining
`34` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·101 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base312131417

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 12, 13, 14, 17}

/-- The cap. -/
def Y : ℕ := 268435456

/-- The edge of the seed interval. -/
def E : ℕ := 101

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (12, 1), (13, 1), (14, 1),
   (17, 1), (3, 3), (3, 4), (12, 2), (13, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (12, 1), (13, 1), (14, 1),
   (17, 1), (3, 3), (3, 4), (12, 2), (13, 2),
   (14, 2), (3, 5), (17, 2), (3, 6), (12, 3),
   (3, 7), (13, 3), (14, 3), (17, 3), (3, 8),
   (3, 9), (12, 4), (13, 4), (14, 4), (3, 10),
   (17, 4), (3, 11), (12, 5), (13, 5), (3, 12),
   (14, 5), (17, 5), (3, 13), (12, 6), (3, 14),
   (13, 6), (14, 6), (3, 15), (17, 6), (12, 7),
   (3, 16), (13, 7), (14, 7), (3, 17)]

theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide

theorem D₀_nonempty : D₀.Nonempty := by decide

theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ 18 := by decide

theorem bound_Y : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < Y → p.2 < 18 := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ 18 ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)
  have := pow_ge p.1 h1
  unfold labelWeight at h3
  omega

theorem labelsBelow_Y : labelsBelow D₀ 1 Y =
    (D₀ ×ˢ Finset.range 18).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < Y) :=
  labelsBelow_eq_of_range bound_Y (by decide)

theorem labelsBelow_eq : labelsBelow D₀ 1 Y = lsAll.toFinset := by
  rw [labelsBelow_Y]; decide

theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ 1 Y := by
  rw [labelsBelow_eq]; decide

theorem lsU_nodup : lsU.Nodup := by decide

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 388 + 101 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     161, 134, 138, 146, 135, 139, 147, 152, 141, 149, 153, 176,
     165, 169, 142, 150, 154, 143, 151, 155, 178, 167, 157, 179,
     184, 173, 181, 185, 158, 202, 210, 159, 182, 186, 175, 183,
     187, 217, 240, 189, 233, 206, 214, 218, 207, 190, 219, 242,
     191, 221, 243, 248, 237, 245, 249, 222, 264, 272, 223, 246,
     250, 239, 247, 251]
  , [     262, 266, 253, 263, 267, 275, 280, 269, 254, 281, 304, 255,
     297, 270, 278, 282, 271, 279, 283, 306, 295, 285, 307, 312,
     301, 309, 313, 286, 330, 338, 287, 310, 314, 303, 311, 315,
     345, 368, 317, 361, 334, 342, 346, 335, 318, 347, 370, 319,
     349, 371, 376, 365, 373, 377, 350, 543, 566, 351, 374, 378,
     367, 375, 379, 385]
  , [     617, 381, 598, 602, 591, 386, 603, 382, 387, 392, 383, 389,
     393, 401, 633, 606, 417, 390, 394, 402, 391, 395, 403, 408,
     397, 405, 409, 432, 421, 425, 398, 406, 410, 399, 407, 411,
     434, 423, 413, 435, 440, 429, 437, 441, 414, 458, 466, 415,
     438, 442, 431, 439, 443, 473, 496, 445, 489, 462, 470, 474,
     463, 446, 475, 498]
  , [     447, 477, 499, 504, 493, 501, 505, 478, 671, 694, 479, 502,
     506, 495, 503, 507, 701, 745, 509, 726, 730, 719, 702, 731,
     510, 703, 733, 511, 760, 749, 757, 761, 734, 776, 784, 735,
     758, 762, 751, 759, 763, 774, 778, 765, 775, 779, 787, 792,
     781, 766, 793, 816, 767, 809, 782, 790, 794, 783, 791, 795,
     818, 807, 797, 819]
  , [     824, 813, 821, 825, 798, 842, 850, 799, 822, 826, 815, 823,
     827, 857, 880, 829, 873, 846, 854, 858, 847, 830, 859, 882,
     831, 861, 883, 888, 877, 885, 889, 862]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 288,
    maskSum lsU (getMask i) = i + 101 := by decide

theorem M_ok : ∀ i ∈ Finset.range 288,
    maskSum lsU (getMask i) = i + 101 := by
  intro i hi
  have hi' : i < 288 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 101 ≤ n → n ≤ 388 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 101), ?_⟩
  have h := M_ok (n - 101) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 101 ≤ n → n + 101 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 101 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 101 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (101 : ℚ) - 1 ≤
      (268435456 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base312131417
