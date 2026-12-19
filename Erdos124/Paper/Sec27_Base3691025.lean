import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 9, 10, 25}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 9, 10, 25}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `222` entries for the `10` smallest labels of the row; the remaining
`33` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·33 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3691025

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 9, 10, 25}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 33

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (10, 1),
   (25, 1), (3, 3), (6, 2), (3, 4), (9, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (10, 1),
   (25, 1), (3, 3), (6, 2), (3, 4), (9, 2),
   (10, 2), (6, 3), (3, 5), (25, 2), (3, 6),
   (9, 3), (10, 3), (6, 4), (3, 7), (3, 8),
   (9, 4), (6, 5), (10, 4), (25, 3), (3, 9),
   (6, 6), (3, 10), (9, 5), (10, 5), (3, 11),
   (6, 7), (25, 4), (3, 12), (9, 6), (10, 6),
   (3, 13), (6, 8), (3, 14), (9, 7), (25, 5),
   (10, 7), (6, 9), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 254 + 33 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     66, 30, 48, 67, 31, 49, 69, 38, 50, 70, 39, 51,
     71, 45, 53, 77, 46, 54, 78, 47, 55, 79, 87, 61,
     141, 93, 62, 142, 94, 63, 143, 95, 113, 193, 102, 114,
     194, 103, 115, 195, 109, 117, 197, 110, 118, 198, 111, 119,
     199, 173, 125, 205, 174, 126, 206, 175, 127, 207, 215, 189,
     261, 221, 190, 262]
  , [     222, 191, 263, 223, 241, 269, 230, 242, 270, 231, 243, 271,
     237, 245, 321, 238, 246, 322, 239, 247, 323, 287, 253, 325,
     294, 254, 326, 295, 255, 327, 301, 309, 333, 302, 310, 334,
     303, 311, 335, 343, 317, 397, 349, 318, 398, 350, 319, 399,
     351, 369, 449, 358, 370, 450, 359, 371, 451, 365, 373, 453,
     366, 374, 454, 367]
  , [     375, 455, 429, 381, 461, 430, 382, 462, 431, 383, 463, 471,
     445, 773, 477, 446, 774, 478, 447, 775, 479, 497, 781, 486,
     498, 782, 487, 499, 783, 493, 501, 833, 494, 502, 834, 495,
     503, 835, 799, 509, 837, 806, 510, 838, 807, 511, 839, 813,
     821, 845, 814, 822, 846, 815, 823, 847, 855, 829, 909, 861,
     830, 910, 862, 831]
  , [     911, 863, 881, 961, 870, 882, 962, 871, 883, 963, 877, 885,
     965, 878, 886, 966, 879, 887, 967, 941, 893, 973, 942, 894,
     974, 943, 895, 975, 983, 957]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 222,
    maskSum lsU (getMask i) = i + 33 := by decide

theorem M_ok : ∀ i ∈ Finset.range 222,
    maskSum lsU (getMask i) = i + 33 := by
  intro i hi
  have hi' : i < 222 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 33 ≤ n → n ≤ 254 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 33), ?_⟩
  have h := M_ok (n - 33) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 33 ≤ n → n + 33 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 33 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 33 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (33 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3691025
