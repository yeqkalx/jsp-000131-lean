import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 8, 11}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 8, 11}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `229` entries for the `10` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·69 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base36811

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 8, 11}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 69

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (8, 1), (3, 2), (11, 1),
   (3, 3), (6, 2), (8, 2), (3, 4), (11, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (8, 1), (3, 2), (11, 1),
   (3, 3), (6, 2), (8, 2), (3, 4), (11, 2),
   (6, 3), (3, 5), (8, 3), (3, 6), (6, 4),
   (11, 3), (3, 7), (8, 4), (3, 8), (6, 5),
   (11, 4), (3, 9), (8, 5), (6, 6), (3, 10),
   (11, 5), (3, 11), (8, 6), (6, 7), (3, 12),
   (3, 13), (6, 8), (11, 6), (8, 7), (3, 14),
   (6, 9), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 297 + 69 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     98, 94, 100, 99, 95, 101, 105, 137, 102, 106, 138, 103,
     107, 116, 109, 141, 117, 110, 142, 118, 111, 143, 119, 123,
     155, 125, 157, 266, 126, 158, 164, 127, 159, 165, 169, 270,
     166, 170, 271, 167, 171, 180, 173, 201, 181, 174, 202, 182,
     175, 203, 183, 187, 512, 189, 206, 513, 190, 207, 224, 191,
     219, 225, 221, 330]
  , [     226, 222, 228, 227, 223, 229, 233, 334, 230, 234, 335, 231,
     235, 244, 237, 349, 245, 238, 350, 246, 239, 351, 247, 251,
     393, 253, 362, 394, 254, 363, 372, 255, 397, 373, 366, 398,
     374, 367, 399, 375, 379, 411, 381, 413, 571, 382, 414, 420,
     383, 415, 421, 425, 575, 422, 426, 605, 423, 427, 436, 429,
     457, 437, 430, 458]
  , [     438, 431, 459, 439, 443, 619, 445, 462, 653, 446, 463, 480,
     447, 475, 481, 477, 635, 482, 478, 484, 483, 479, 485, 489,
     639, 486, 490, 681, 487, 491, 500, 493, 679, 501, 494, 685,
     502, 495, 686, 503, 507, 687, 509, 695, 699, 510, 701, 718,
     511, 702, 719, 736, 703, 731, 737, 733, 842, 738, 734, 740,
     739, 735, 741, 745]
  , [     846, 742, 746, 847, 743, 747, 756, 749, 861, 757, 750, 862,
     758, 751, 863, 759, 763, 905, 765, 874, 906, 766, 875, 884,
     767, 909, 885, 878, 910, 886, 879, 911, 887, 891, 923, 893,
     925]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 229,
    maskSum lsU (getMask i) = i + 69 := by decide

theorem M_ok : ∀ i ∈ Finset.range 229,
    maskSum lsU (getMask i) = i + 69 := by
  intro i hi
  have hi' : i < 229 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 69 ≤ n → n ≤ 297 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 69), ?_⟩
  have h := M_ok (n - 69) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 69 ≤ n → n + 69 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 69 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 69 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (69 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base36811
