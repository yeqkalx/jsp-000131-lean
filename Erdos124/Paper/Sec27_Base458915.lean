import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 8, 9, 15}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 8, 9, 15}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `140` entries for the `10` smallest labels of the row; the remaining
`31` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·76 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base458915

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 8, 9, 15}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 76

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (9, 1), (15, 1),
   (4, 2), (5, 2), (4, 3), (8, 2), (9, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (9, 1), (15, 1),
   (4, 2), (5, 2), (4, 3), (8, 2), (9, 2),
   (5, 3), (15, 2), (4, 4), (8, 3), (5, 4),
   (9, 3), (4, 5), (5, 5), (15, 3), (4, 6),
   (8, 4), (9, 4), (5, 6), (4, 7), (8, 5),
   (15, 4), (9, 5), (4, 8), (5, 7), (4, 9),
   (8, 6), (5, 8), (9, 6), (15, 5), (4, 10),
   (5, 9), (8, 7), (4, 11), (9, 7), (5, 10),
   (15, 6)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 215 + 76 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     133, 125, 126, 144, 160, 135, 127, 145, 146, 141, 142, 148,
     147, 163, 143, 149, 150, 154, 170, 176, 151, 155, 171, 177,
     157, 158, 174, 180, 179, 159, 175, 181, 182, 186, 205, 206,
     183, 187, 227, 207, 189, 190, 218, 234, 240, 191, 219, 235,
     241, 221, 222, 238, 244, 243, 223, 239, 245, 246, 250, 602,
     388, 247, 251, 603]
  , [     389, 253, 254, 400, 416, 391, 255, 401, 402, 397, 398, 404,
     403, 419, 399, 405, 406, 410, 426, 432, 407, 411, 427, 433,
     413, 414, 430, 436, 435, 415, 431, 437, 438, 442, 461, 462,
     439, 443, 483, 463, 445, 446, 474, 490, 496, 447, 475, 491,
     497, 477, 478, 494, 500, 499, 479, 495, 501, 502, 506, 730,
     746, 503, 507, 731]
  , [     747, 509, 510, 734, 750, 756, 511, 735, 751, 757, 758, 762]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 140,
    maskSum lsU (getMask i) = i + 76 := by decide

theorem M_ok : ∀ i ∈ Finset.range 140,
    maskSum lsU (getMask i) = i + 76 := by
  intro i hi
  have hi' : i < 140 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 76 ≤ n → n ≤ 215 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 76), ?_⟩
  have h := M_ok (n - 76) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 76 ≤ n → n + 76 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 76 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 76 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (76 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base458915
