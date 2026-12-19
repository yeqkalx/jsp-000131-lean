import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 9, 10, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 9, 10, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `228` entries for the `10` smallest labels of the row; the remaining
`33` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·27 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3691019

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 9, 10, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 27

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (10, 1),
   (19, 1), (3, 3), (6, 2), (3, 4), (9, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (10, 1),
   (19, 1), (3, 3), (6, 2), (3, 4), (9, 2),
   (10, 2), (6, 3), (3, 5), (19, 2), (3, 6),
   (9, 3), (10, 3), (6, 4), (3, 7), (3, 8),
   (9, 4), (19, 3), (6, 5), (10, 4), (3, 9),
   (6, 6), (3, 10), (9, 5), (10, 5), (19, 4),
   (3, 11), (6, 7), (3, 12), (9, 6), (10, 6),
   (3, 13), (6, 8), (19, 5), (3, 14), (9, 7),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 254 + 27 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     15, 23, 48, 65, 29, 49, 66, 30, 50, 67, 31, 51,
     69, 45, 53, 70, 46, 54, 71, 47, 55, 77, 85, 61,
     78, 86, 62, 79, 87, 63, 141, 93, 113, 142, 94, 114,
     143, 95, 115, 193, 109, 117, 194, 110, 118, 195, 111, 119,
     197, 173, 125, 198, 174, 126, 199, 175, 127, 205, 213, 189,
     206, 214, 190, 207]
  , [     215, 191, 261, 221, 241, 262, 222, 242, 263, 223, 243, 269,
     237, 245, 270, 238, 246, 271, 239, 247, 321, 285, 253, 322,
     286, 254, 323, 287, 255, 325, 301, 309, 326, 302, 310, 327,
     303, 311, 333, 341, 317, 334, 342, 318, 335, 343, 319, 397,
     349, 369, 398, 350, 370, 399, 351, 371, 449, 365, 373, 450,
     366, 374, 451, 367]
  , [     375, 453, 429, 381, 454, 430, 382, 455, 431, 383, 461, 469,
     445, 462, 470, 446, 463, 471, 447, 773, 477, 497, 774, 478,
     498, 775, 479, 499, 781, 493, 501, 782, 494, 502, 783, 495,
     503, 833, 797, 509, 834, 798, 510, 835, 799, 511, 837, 813,
     821, 838, 814, 822, 839, 815, 823, 845, 853, 829, 846, 854,
     830, 847, 855, 831]
  , [     909, 861, 881, 910, 862, 882, 911, 863, 883, 961, 877, 885,
     962, 878, 886, 963, 879, 887, 965, 941, 893, 966, 942, 894,
     967, 943, 895, 973, 981, 957, 974, 982, 958, 975, 983, 959]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 228,
    maskSum lsU (getMask i) = i + 27 := by decide

theorem M_ok : ∀ i ∈ Finset.range 228,
    maskSum lsU (getMask i) = i + 27 := by
  intro i hi
  have hi' : i < 228 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 27 ≤ n → n ≤ 254 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 27), ?_⟩
  have h := M_ok (n - 27) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 27 ≤ n → n + 27 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 27 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 27 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (27 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3691019
