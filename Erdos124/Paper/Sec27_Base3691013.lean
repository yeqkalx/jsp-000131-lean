import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 9, 10, 13}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 9, 10, 13}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `234` entries for the `10` smallest labels of the row; the remaining
`34` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·21 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3691013

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 9, 10, 13}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 21

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (10, 1),
   (13, 1), (3, 3), (6, 2), (3, 4), (9, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (10, 1),
   (13, 1), (3, 3), (6, 2), (3, 4), (9, 2),
   (10, 2), (13, 2), (6, 3), (3, 5), (3, 6),
   (9, 3), (10, 3), (6, 4), (3, 7), (13, 3),
   (3, 8), (9, 4), (6, 5), (10, 4), (3, 9),
   (13, 4), (6, 6), (3, 10), (9, 5), (10, 5),
   (3, 11), (6, 7), (13, 5), (3, 12), (9, 6),
   (10, 6), (3, 13), (6, 8), (3, 14), (9, 7),
   (13, 6), (10, 7), (6, 9), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 254 + 21 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     13, 21, 48, 14, 22, 49, 15, 23, 50, 65, 29, 51,
     66, 30, 53, 67, 31, 54, 69, 47, 55, 70, 82, 61,
     71, 83, 62, 77, 85, 63, 78, 86, 113, 79, 87, 114,
     141, 93, 115, 142, 94, 117, 143, 95, 118, 193, 111, 119,
     194, 158, 125, 195, 159, 126, 197, 175, 127, 198, 210, 189,
     199, 211, 190, 205]
  , [     213, 191, 206, 214, 241, 207, 215, 242, 261, 221, 243, 262,
     222, 245, 263, 223, 246, 269, 239, 247, 270, 278, 253, 271,
     279, 254, 321, 285, 255, 322, 286, 309, 323, 287, 310, 325,
     303, 311, 326, 338, 317, 327, 339, 318, 333, 341, 319, 334,
     342, 369, 335, 343, 370, 397, 349, 371, 398, 350, 373, 399,
     351, 374, 449, 367]
  , [     375, 450, 414, 381, 451, 415, 382, 453, 431, 383, 454, 466,
     445, 455, 467, 446, 461, 469, 447, 462, 470, 497, 463, 471,
     498, 773, 477, 499, 774, 478, 501, 775, 479, 502, 781, 495,
     503, 782, 790, 509, 783, 791, 510, 833, 797, 511, 834, 798,
     821, 835, 799, 822, 837, 815, 823, 838, 850, 829, 839, 851,
     830, 845, 853, 831]
  , [     846, 854, 881, 847, 855, 882, 909, 861, 883, 910, 862, 885,
     911, 863, 886, 961, 879, 887, 962, 926, 893, 963, 927, 894,
     965, 943, 895, 966, 978, 957, 967, 979, 958, 973, 981, 959,
     974, 982, 1009, 975, 983, 1010]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 234,
    maskSum lsU (getMask i) = i + 21 := by decide

theorem M_ok : ∀ i ∈ Finset.range 234,
    maskSum lsU (getMask i) = i + 21 := by
  intro i hi
  have hi' : i < 234 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 21 ≤ n → n ≤ 254 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 21), ?_⟩
  have h := M_ok (n - 21) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 21 ≤ n → n + 21 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 21 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 21 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (21 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

/-- A concrete instance: `D = {3, 6, 9, 10, 13}`. -/
def D₁ : Finset ℕ := {3, 6, 9, 10, 13}

theorem sigma_D₁ : ∑ d ∈ D₁, (d - 1 : ℚ)⁻¹ = 367 / 360 := by
  unfold D₁; norm_num

theorem B_D₁ : ∑ d ∈ D₁, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 2167 / 360 := by
  unfold D₁; norm_num

theorem erdos124_D₁ : ∀ᶠ n in atTop, n ∈ ∑ d ∈ D₁, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_contains (D := D₁) (by decide) (by decide) ?_ ?_
  · rw [sigma_D₁]; norm_num
  · rw [B_D₁, sigma_D₁]; norm_num

end Erdos124.Paper.Base3691013
