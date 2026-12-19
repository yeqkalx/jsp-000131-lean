import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 11, 14}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 11, 14}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `200` entries for the `10` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·111 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base351114

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 11, 14}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 111

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (11, 1), (14, 1),
   (5, 2), (3, 3), (3, 4), (11, 2), (5, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (11, 1), (14, 1),
   (5, 2), (3, 3), (3, 4), (11, 2), (5, 3),
   (14, 2), (3, 5), (5, 4), (3, 6), (11, 3),
   (3, 7), (14, 3), (5, 5), (3, 8), (11, 4),
   (5, 6), (3, 9), (14, 4), (3, 10), (5, 7),
   (11, 5), (3, 11), (5, 8), (3, 12), (14, 5),
   (3, 13), (11, 6), (5, 9), (3, 14), (14, 6),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 310 + 111 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     154, 151, 194, 155, 156, 195, 168, 157, 200, 158, 256, 170,
     159, 202, 171, 172, 203, 179, 173, 211, 174, 181, 206, 175,
     262, 186, 183, 218, 187, 188, 219, 220, 189, 232, 190, 270,
     222, 191, 234, 223, 282, 235, 236, 283, 243, 237, 296, 238,
     245, 286, 239, 298, 250, 247, 299, 251, 252, 307, 301, 253,
     302, 254, 334, 303]
  , [     255, 314, 311, 346, 315, 316, 347, 348, 317, 360, 318, 604,
     350, 319, 362, 351, 606, 363, 364, 607, 371, 365, 620, 366,
     373, 621, 367, 384, 378, 375, 385, 379, 380, 631, 641, 381,
     388, 382, 392, 389, 383, 390, 648, 394, 391, 646, 395, 396,
     647, 403, 397, 652, 398, 405, 448, 399, 654, 410, 407, 450,
     411, 412, 451, 424]
  , [     413, 456, 414, 680, 426, 415, 458, 427, 428, 459, 435, 429,
     467, 430, 437, 462, 431, 686, 442, 439, 474, 443, 444, 475,
     476, 445, 488, 446, 732, 478, 447, 490, 479, 734, 491, 492,
     735, 499, 493, 748, 494, 501, 749, 495, 750, 506, 503, 751,
     507, 508, 759, 811, 509, 764, 510, 813, 765, 511, 766, 846,
     815, 767, 826, 823]
  , [     858, 827, 828, 859, 860, 829, 872, 830]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 200,
    maskSum lsU (getMask i) = i + 111 := by decide

theorem M_ok : ∀ i ∈ Finset.range 200,
    maskSum lsU (getMask i) = i + 111 := by
  intro i hi
  have hi' : i < 200 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 111 ≤ n → n ≤ 310 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 111), ?_⟩
  have h := M_ok (n - 111) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 111 ≤ n → n + 111 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 111 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 111 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (111 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base351114
