import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 12, 14}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 12, 14}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `246` entries for the `10` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·100 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base351214

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 12, 14}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 100

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (12, 1), (14, 1),
   (5, 2), (3, 3), (3, 4), (5, 3), (12, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (12, 1), (14, 1),
   (5, 2), (3, 3), (3, 4), (5, 3), (12, 2),
   (14, 2), (3, 5), (5, 4), (3, 6), (12, 3),
   (3, 7), (14, 3), (5, 5), (3, 8), (5, 6),
   (3, 9), (12, 4), (14, 4), (3, 10), (5, 7),
   (3, 11), (12, 5), (5, 8), (3, 12), (14, 5),
   (3, 13), (5, 9), (12, 6), (3, 14), (14, 6),
   (5, 10), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 345 + 100 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     146, 139, 140, 147, 148, 141, 160, 142, 192, 150, 143, 162,
     151, 194, 163, 155, 156, 196, 165, 157, 166, 158, 198, 167,
     159, 178, 171, 172, 179, 180, 173, 212, 174, 224, 182, 175,
     214, 183, 226, 215, 187, 188, 219, 220, 189, 229, 190, 230,
     222, 191, 231, 223, 242, 235, 236, 243, 244, 237, 291, 238,
     284, 246, 239, 285]
  , [     247, 286, 326, 251, 252, 306, 299, 253, 307, 254, 301, 340,
     255, 352, 310, 303, 342, 311, 354, 343, 315, 316, 347, 348,
     317, 357, 318, 358, 350, 319, 359, 351, 370, 363, 364, 371,
     372, 365, 599, 366, 572, 374, 367, 573, 375, 385, 614, 379,
     380, 615, 387, 381, 619, 382, 389, 628, 383, 393, 622, 391,
     630, 402, 395, 396]
  , [     403, 404, 397, 416, 398, 448, 406, 399, 418, 407, 450, 419,
     411, 412, 452, 421, 413, 422, 414, 454, 423, 415, 434, 427,
     428, 435, 436, 429, 468, 430, 480, 438, 431, 470, 439, 482,
     471, 443, 444, 475, 476, 445, 485, 446, 486, 478, 447, 487,
     479, 498, 491, 492, 499, 500, 493, 727, 494, 700, 502, 495,
     701, 503, 702, 742]
  , [     507, 508, 743, 735, 509, 747, 510, 755, 756, 511, 803, 750,
     796, 758, 751, 797, 759, 798, 838, 763, 764, 818, 811, 765,
     819, 766, 813, 852, 767, 864, 822, 815, 854, 823, 866, 855,
     827, 828, 859, 860, 829, 869, 830, 870, 862, 831, 871, 863,
     882, 875, 876, 883, 884, 877]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 246,
    maskSum lsU (getMask i) = i + 100 := by decide

theorem M_ok : ∀ i ∈ Finset.range 246,
    maskSum lsU (getMask i) = i + 100 := by
  intro i hi
  have hi' : i < 246 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 100 ≤ n → n ≤ 345 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 100), ?_⟩
  have h := M_ok (n - 100) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 100 ≤ n → n + 100 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 100 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 100 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (100 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base351214
