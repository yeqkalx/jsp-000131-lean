import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 12, 13, 30}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 12, 13, 30}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `200` entries for the `10` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·88 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base37121330

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 12, 13, 30}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 88

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (12, 1), (13, 1),
   (3, 3), (30, 1), (7, 2), (3, 4), (12, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (12, 1), (13, 1),
   (3, 3), (30, 1), (7, 2), (3, 4), (12, 2),
   (13, 2), (3, 5), (7, 3), (3, 6), (30, 2),
   (12, 3), (3, 7), (13, 3), (7, 4), (3, 8),
   (7, 5), (3, 9), (12, 4), (30, 3), (13, 4),
   (3, 10), (7, 6), (3, 11), (12, 5), (13, 5),
   (3, 12), (30, 4), (7, 7), (3, 13), (12, 6),
   (3, 14), (13, 6), (7, 8), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 287 + 88 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     111, 119, 158, 124, 123, 159, 125, 167, 178, 172, 126, 179,
     173, 127, 211, 205, 174, 182, 224, 175, 183, 225, 188, 187,
     271, 189, 219, 228, 221, 190, 229, 240, 191, 233, 230, 223,
     294, 231, 242, 236, 235, 243, 237, 245, 301, 309, 238, 246,
     302, 239, 247, 303, 252, 251, 316, 253, 512, 317, 347, 254,
     349, 318, 255, 368]
  , [     319, 361, 358, 351, 517, 359, 370, 364, 363, 371, 365, 373,
     412, 411, 366, 374, 525, 367, 375, 414, 380, 379, 415, 381,
     423, 434, 428, 382, 435, 429, 383, 467, 461, 430, 438, 480,
     431, 439, 481, 444, 443, 555, 445, 475, 484, 477, 446, 485,
     496, 447, 489, 486, 479, 572, 487, 498, 492, 491, 499, 493,
     501, 613, 624, 494]
  , [     502, 614, 495, 503, 615, 508, 507, 619, 509, 621, 629, 668,
     510, 622, 630, 511, 623, 631, 670, 636, 635, 671, 637, 679,
     690, 684, 638, 691, 685, 639, 723, 717, 686, 694, 736, 687,
     695, 737, 700, 699, 783, 701, 731, 740, 733, 702, 741, 752,
     703, 745, 742, 735, 806, 743, 754, 748, 747, 755, 749, 757,
     813, 821, 750, 758]
  , [     814, 751, 759, 815, 764, 763, 828, 765]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 200,
    maskSum lsU (getMask i) = i + 88 := by decide

theorem M_ok : ∀ i ∈ Finset.range 200,
    maskSum lsU (getMask i) = i + 88 := by
  intro i hi
  have hi' : i < 200 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 88 ≤ n → n ≤ 287 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 88), ?_⟩
  have h := M_ok (n - 88) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 88 ≤ n → n + 88 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 88 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 88 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (88 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base37121330
