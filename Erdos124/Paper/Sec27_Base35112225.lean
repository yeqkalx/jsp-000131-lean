import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 11, 22, 25}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 11, 22, 25}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `154` entries for the `10` smallest labels of the row; the remaining
`31` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·88 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base35112225

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 11, 22, 25}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 88

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (11, 1), (22, 1),
   (5, 2), (25, 1), (3, 3), (3, 4), (11, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (11, 1), (22, 1),
   (5, 2), (25, 1), (3, 3), (3, 4), (11, 2),
   (5, 3), (3, 5), (22, 2), (5, 4), (25, 2),
   (3, 6), (11, 3), (3, 7), (5, 5), (3, 8),
   (22, 3), (11, 4), (5, 6), (25, 3), (3, 9),
   (3, 10), (5, 7), (11, 5), (3, 11), (22, 4),
   (5, 8), (25, 4), (3, 12), (3, 13), (11, 6),
   (5, 9), (3, 14), (22, 5), (5, 10), (25, 5),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 241 + 88 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     122, 119, 186, 123, 124, 187, 188, 125, 235, 126, 263, 190,
     127, 268, 191, 272, 242, 239, 270, 243, 244, 271, 248, 245,
     276, 246, 280, 250, 247, 278, 251, 252, 279, 512, 253, 284,
     254, 299, 285, 255, 286, 301, 400, 287, 520, 306, 303, 402,
     307, 308, 403, 312, 309, 408, 310, 357, 314, 311, 410, 315,
     316, 411, 363, 317]
  , [     427, 318, 365, 414, 319, 534, 370, 367, 434, 371, 372, 435,
     376, 373, 440, 374, 542, 378, 375, 442, 379, 380, 443, 444,
     381, 491, 382, 568, 446, 383, 566, 447, 570, 498, 495, 571,
     499, 500, 619, 504, 501, 574, 502, 670, 506, 503, 626, 507,
     508, 627, 628, 509, 632, 510, 696, 630, 511, 634, 631, 698,
     635, 636, 699, 700]
  , [     637, 747, 638, 775, 702, 639, 780, 703, 784, 754, 751, 782,
     755, 756, 783, 760, 757, 788, 758, 792, 762, 759, 790, 763,
     764, 791]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 154,
    maskSum lsU (getMask i) = i + 88 := by decide

theorem M_ok : ∀ i ∈ Finset.range 154,
    maskSum lsU (getMask i) = i + 88 := by
  intro i hi
  have hi' : i < 154 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 88 ≤ n → n ≤ 241 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base35112225
