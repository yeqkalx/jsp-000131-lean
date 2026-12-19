import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 11, 30}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 11, 30}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `236` entries for the `10` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·36 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791130

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 11, 30}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 36

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (11, 1),
   (3, 3), (30, 1), (7, 2), (3, 4), (9, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (11, 1),
   (3, 3), (30, 1), (7, 2), (3, 4), (9, 2),
   (11, 2), (3, 5), (7, 3), (3, 6), (9, 3),
   (30, 2), (11, 3), (3, 7), (7, 4), (3, 8),
   (9, 4), (11, 4), (7, 5), (3, 9), (30, 3),
   (3, 10), (9, 5), (7, 6), (11, 5), (3, 11),
   (3, 12), (9, 6), (30, 4), (7, 7), (3, 13),
   (11, 6), (3, 14), (9, 7), (7, 8), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 271 + 36 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     30, 35, 48, 31, 67, 49, 69, 38, 81, 44, 39, 52,
     45, 71, 53, 77, 46, 85, 54, 47, 60, 55, 79, 61,
     87, 133, 93, 62, 98, 134, 63, 99, 112, 95, 141, 113,
     149, 102, 142, 108, 103, 116, 109, 151, 117, 157, 110, 162,
     118, 111, 124, 119, 159, 125, 177, 197, 166, 126, 172, 167,
     127, 173, 199, 181]
  , [     205, 174, 213, 182, 175, 188, 183, 207, 189, 215, 284, 221,
     190, 226, 321, 191, 227, 240, 223, 304, 241, 323, 230, 325,
     236, 231, 244, 237, 308, 245, 327, 238, 333, 246, 239, 252,
     247, 316, 253, 335, 317, 343, 254, 349, 318, 255, 390, 319,
     355, 368, 351, 397, 369, 405, 358, 398, 364, 359, 372, 365,
     407, 373, 413, 366]
  , [     418, 374, 367, 380, 375, 415, 381, 433, 453, 422, 382, 428,
     423, 383, 429, 455, 437, 461, 430, 469, 438, 431, 444, 439,
     463, 445, 471, 796, 477, 446, 482, 833, 447, 483, 496, 479,
     816, 497, 835, 486, 837, 492, 487, 500, 493, 820, 501, 839,
     494, 845, 502, 495, 508, 503, 828, 509, 847, 829, 855, 510,
     861, 830, 511, 902]
  , [     831, 867, 880, 863, 909, 881, 917, 870, 910, 876, 871, 884,
     877, 919, 885, 925, 878, 930, 886, 879, 892, 887, 927, 893,
     945, 965, 934, 894, 940, 935, 895, 941, 967, 949, 973, 942,
     981, 950, 943, 956, 951, 975, 957, 983]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 236,
    maskSum lsU (getMask i) = i + 36 := by decide

theorem M_ok : ∀ i ∈ Finset.range 236,
    maskSum lsU (getMask i) = i + 36 := by
  intro i hi
  have hi' : i < 236 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 36 ≤ n → n ≤ 271 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 36), ?_⟩
  have h := M_ok (n - 36) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 36 ≤ n → n + 36 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 36 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 36 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (36 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3791130
