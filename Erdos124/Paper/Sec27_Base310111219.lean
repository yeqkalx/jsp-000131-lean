import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 10, 11, 12, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 10, 11, 12, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `194` entries for the `10` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·100 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base310111219

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 10, 11, 12, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 100

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (10, 1), (11, 1), (12, 1),
   (19, 1), (3, 3), (3, 4), (10, 2), (11, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (10, 1), (11, 1), (12, 1),
   (19, 1), (3, 3), (3, 4), (10, 2), (11, 2),
   (12, 2), (3, 5), (19, 2), (3, 6), (10, 3),
   (11, 3), (12, 3), (3, 7), (3, 8), (19, 3),
   (10, 4), (11, 4), (3, 9), (12, 4), (3, 10),
   (10, 5), (19, 4), (11, 5), (3, 11), (12, 5),
   (3, 12), (10, 6), (3, 13), (11, 6), (19, 5),
   (12, 6), (3, 14), (10, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 293 + 100 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     134, 138, 140, 135, 139, 141, 149, 153, 192, 162, 164, 142,
     150, 154, 143, 151, 155, 157, 196, 166, 170, 172, 167, 158,
     173, 181, 159, 198, 202, 204, 174, 182, 186, 175, 183, 187,
     189, 228, 206, 214, 218, 207, 190, 219, 221, 191, 230, 234,
     236, 231, 222, 237, 245, 223, 315, 317, 356, 238, 246, 250,
     239, 247, 251, 253]
  , [     319, 358, 362, 364, 359, 254, 365, 373, 255, 559, 567, 571,
     366, 374, 378, 367, 375, 379, 381, 603, 385, 575, 614, 618,
     382, 615, 386, 383, 392, 387, 389, 393, 401, 622, 630, 634,
     390, 394, 396, 391, 395, 397, 405, 409, 448, 418, 420, 398,
     406, 410, 399, 407, 411, 413, 452, 422, 426, 428, 423, 414,
     429, 437, 415, 454]
  , [     458, 460, 430, 438, 442, 431, 439, 443, 445, 484, 462, 470,
     474, 463, 446, 475, 477, 447, 486, 490, 492, 487, 478, 493,
     501, 479, 687, 695, 699, 494, 502, 506, 495, 503, 507, 509,
     731, 733, 703, 742, 746, 510, 743, 734, 511, 757, 735, 827,
     829, 868, 750, 758, 762, 751, 759, 763, 765, 831, 870, 874,
     876, 871, 766, 877]
  , [     885, 767]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 194,
    maskSum lsU (getMask i) = i + 100 := by decide

theorem M_ok : ∀ i ∈ Finset.range 194,
    maskSum lsU (getMask i) = i + 100 := by
  intro i hi
  have hi' : i < 194 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 100 ≤ n → n ≤ 293 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base310111219
