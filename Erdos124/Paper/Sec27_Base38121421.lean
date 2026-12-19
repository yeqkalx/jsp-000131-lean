import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 12, 14, 21}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 12, 14, 21}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `250` entries for the `10` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·67 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38121421

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 12, 14, 21}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 67

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (12, 1), (14, 1),
   (21, 1), (3, 3), (8, 2), (3, 4), (12, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (12, 1), (14, 1),
   (21, 1), (3, 3), (8, 2), (3, 4), (12, 2),
   (14, 2), (3, 5), (21, 2), (8, 3), (3, 6),
   (12, 3), (3, 7), (14, 3), (8, 4), (3, 8),
   (21, 3), (3, 9), (12, 4), (8, 5), (14, 4),
   (3, 10), (3, 11), (21, 4), (12, 5), (8, 6),
   (3, 12), (14, 5), (3, 13), (8, 7), (12, 6),
   (21, 5), (3, 14), (14, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 316 + 67 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     63, 103, 108, 94, 107, 109, 95, 117, 131, 133, 110, 144,
     118, 111, 134, 119, 124, 135, 123, 125, 139, 141, 147, 149,
     126, 259, 142, 127, 150, 143, 165, 151, 156, 169, 155, 157,
     197, 267, 167, 172, 158, 171, 173, 159, 181, 204, 210, 174,
     205, 182, 175, 283, 183, 188, 228, 187, 189, 229, 215, 220,
     233, 190, 221, 338]
  , [     191, 231, 236, 222, 235, 237, 223, 245, 315, 317, 238, 343,
     246, 239, 318, 247, 252, 319, 251, 253, 350, 363, 365, 351,
     254, 387, 389, 255, 400, 374, 367, 390, 375, 380, 391, 379,
     381, 395, 397, 403, 405, 382, 526, 398, 383, 406, 399, 421,
     407, 412, 425, 411, 413, 453, 551, 423, 428, 414, 427, 429,
     415, 437, 460, 466]
  , [     430, 461, 438, 431, 567, 439, 444, 484, 443, 445, 485, 471,
     476, 489, 446, 477, 575, 447, 487, 492, 478, 491, 493, 479,
     501, 645, 622, 494, 630, 502, 495, 631, 503, 508, 635, 507,
     509, 653, 659, 661, 638, 510, 654, 639, 511, 655, 677, 663,
     668, 681, 667, 669, 709, 779, 679, 684, 670, 683, 685, 671,
     693, 716, 722, 686]
  , [     717, 694, 687, 795, 695, 700, 740, 699, 701, 741, 727, 732,
     745, 702, 733, 850, 703, 743, 748, 734, 747, 749, 735, 757,
     827, 829, 750, 855, 758, 751, 830, 759, 764, 831, 763, 765,
     862, 875, 877, 863, 766, 899, 901, 767, 912, 886, 879, 902,
     887, 892, 903, 891, 893, 907, 909, 915, 917, 894]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 250,
    maskSum lsU (getMask i) = i + 67 := by decide

theorem M_ok : ∀ i ∈ Finset.range 250,
    maskSum lsU (getMask i) = i + 67 := by
  intro i hi
  have hi' : i < 250 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 67 ≤ n → n ≤ 316 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 67), ?_⟩
  have h := M_ok (n - 67) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 67 ≤ n → n + 67 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 67 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 67 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (67 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base38121421
