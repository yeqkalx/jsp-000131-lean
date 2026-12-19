import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 12, 13}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 12, 13}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `219` entries for the `10` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·113 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base351213

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 12, 13}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 113

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (12, 1), (13, 1),
   (5, 2), (3, 3), (3, 4), (5, 3), (12, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (12, 1), (13, 1),
   (5, 2), (3, 3), (3, 4), (5, 3), (12, 2),
   (13, 2), (3, 5), (5, 4), (3, 6), (12, 3),
   (3, 7), (13, 3), (5, 5), (3, 8), (5, 6),
   (3, 9), (12, 4), (13, 4), (3, 10), (5, 7),
   (3, 11), (12, 5), (13, 5), (5, 8), (3, 12),
   (3, 13), (5, 9), (12, 6), (3, 14), (13, 6),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 331 + 113 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     194, 155, 156, 195, 196, 157, 176, 158, 169, 177, 159, 178,
     199, 171, 172, 180, 204, 173, 181, 174, 182, 185, 175, 183,
     207, 215, 187, 188, 219, 220, 189, 512, 190, 240, 222, 191,
     241, 223, 242, 278, 235, 236, 244, 517, 237, 245, 238, 246,
     249, 239, 247, 286, 297, 251, 252, 306, 327, 253, 300, 254,
     332, 301, 255, 302]
  , [     310, 313, 303, 311, 335, 343, 315, 316, 347, 348, 317, 583,
     318, 368, 350, 319, 369, 351, 370, 566, 363, 364, 372, 591,
     365, 373, 366, 374, 377, 367, 375, 574, 385, 379, 380, 625,
     607, 381, 388, 382, 620, 389, 383, 390, 393, 401, 391, 402,
     623, 395, 396, 404, 635, 397, 405, 398, 406, 409, 399, 407,
     645, 450, 411, 412]
  , [     451, 452, 413, 432, 414, 425, 433, 415, 434, 455, 427, 428,
     436, 460, 429, 437, 430, 438, 441, 431, 439, 463, 471, 443,
     444, 475, 476, 445, 711, 446, 496, 478, 447, 497, 479, 498,
     694, 491, 492, 500, 719, 493, 501, 494, 502, 505, 495, 503,
     702, 752, 507, 508, 753, 735, 509, 790, 510, 748, 756, 511,
     749, 757, 750, 758]
  , [     761, 751, 759, 798, 809, 763, 764, 818, 839, 765, 812, 766,
     844, 813, 767, 814, 822, 825, 815, 823, 847, 855, 827, 828,
     859, 860, 829]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 219,
    maskSum lsU (getMask i) = i + 113 := by decide

theorem M_ok : ∀ i ∈ Finset.range 219,
    maskSum lsU (getMask i) = i + 113 := by
  intro i hi
  have hi' : i < 219 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 113 ≤ n → n ≤ 331 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 113), ?_⟩
  have h := M_ok (n - 113) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 113 ≤ n → n + 113 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 113 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 113 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (113 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base351213
