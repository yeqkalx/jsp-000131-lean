import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 9, 10, 22}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 9, 10, 22}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `225` entries for the `10` smallest labels of the row; the remaining
`33` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·30 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3691022

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 9, 10, 22}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 30

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (10, 1),
   (22, 1), (3, 3), (6, 2), (3, 4), (9, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (10, 1),
   (22, 1), (3, 3), (6, 2), (3, 4), (9, 2),
   (10, 2), (6, 3), (3, 5), (22, 2), (3, 6),
   (9, 3), (10, 3), (6, 4), (3, 7), (3, 8),
   (9, 4), (6, 5), (10, 4), (22, 3), (3, 9),
   (6, 6), (3, 10), (9, 5), (10, 5), (3, 11),
   (22, 4), (6, 7), (3, 12), (9, 6), (10, 6),
   (3, 13), (6, 8), (3, 14), (9, 7), (22, 5),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 254 + 30 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     65, 29, 48, 66, 30, 49, 67, 31, 50, 69, 39, 51,
     70, 45, 53, 71, 46, 54, 77, 47, 55, 78, 86, 61,
     79, 87, 62, 141, 93, 63, 142, 94, 113, 143, 95, 114,
     193, 103, 115, 194, 109, 117, 195, 110, 118, 197, 111, 119,
     198, 173, 125, 199, 174, 126, 205, 175, 127, 206, 214, 189,
     207, 215, 190, 261]
  , [     221, 191, 262, 222, 241, 263, 223, 242, 269, 231, 243, 270,
     237, 245, 271, 238, 246, 321, 239, 247, 322, 286, 253, 323,
     287, 254, 325, 295, 255, 326, 301, 309, 327, 302, 310, 333,
     303, 311, 334, 342, 317, 335, 343, 318, 397, 349, 319, 398,
     350, 369, 399, 351, 370, 449, 359, 371, 450, 365, 373, 451,
     366, 374, 453, 367]
  , [     375, 454, 429, 381, 455, 430, 382, 461, 431, 383, 462, 470,
     445, 463, 471, 446, 773, 477, 447, 774, 478, 497, 775, 479,
     498, 781, 487, 499, 782, 493, 501, 783, 494, 502, 833, 495,
     503, 834, 798, 509, 835, 799, 510, 837, 807, 511, 838, 813,
     821, 839, 814, 822, 845, 815, 823, 846, 854, 829, 847, 855,
     830, 909, 861, 831]
  , [     910, 862, 881, 911, 863, 882, 961, 871, 883, 962, 877, 885,
     963, 878, 886, 965, 879, 887, 966, 941, 893, 967, 942, 894,
     973, 943, 895, 974, 982, 957, 975, 983, 958]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 225,
    maskSum lsU (getMask i) = i + 30 := by decide

theorem M_ok : ∀ i ∈ Finset.range 225,
    maskSum lsU (getMask i) = i + 30 := by
  intro i hi
  have hi' : i < 225 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 30 ≤ n → n ≤ 254 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 30), ?_⟩
  have h := M_ok (n - 30) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 30 ≤ n → n + 30 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 30 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 30 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (30 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3691022
