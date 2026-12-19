import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 11, 28}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 11, 28}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `238` entries for the `10` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·34 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791128

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 11, 28}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 34

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (11, 1),
   (3, 3), (28, 1), (7, 2), (3, 4), (9, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (11, 1),
   (3, 3), (28, 1), (7, 2), (3, 4), (9, 2),
   (11, 2), (3, 5), (7, 3), (3, 6), (9, 3),
   (28, 2), (11, 3), (3, 7), (7, 4), (3, 8),
   (9, 4), (11, 4), (7, 5), (3, 9), (28, 3),
   (3, 10), (9, 5), (7, 6), (11, 5), (3, 11),
   (3, 12), (9, 6), (28, 4), (7, 7), (3, 13),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 271 + 34 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     34, 66, 30, 35, 48, 31, 69, 49, 81, 38, 70, 44,
     39, 52, 45, 77, 53, 85, 46, 78, 54, 47, 60, 55,
     87, 61, 93, 133, 98, 62, 94, 99, 63, 95, 135, 113,
     141, 102, 149, 108, 103, 116, 109, 143, 117, 151, 110, 157,
     118, 111, 124, 119, 163, 125, 159, 197, 177, 126, 166, 198,
     127, 167, 180, 173]
  , [     205, 181, 213, 174, 206, 182, 175, 188, 183, 215, 189, 221,
     284, 226, 190, 222, 227, 191, 223, 286, 241, 304, 230, 325,
     236, 231, 244, 237, 300, 245, 308, 238, 333, 246, 239, 252,
     247, 310, 253, 316, 311, 343, 254, 349, 389, 255, 318, 350,
     355, 319, 351, 391, 369, 397, 358, 405, 364, 359, 372, 365,
     399, 373, 407, 366]
  , [     413, 374, 367, 380, 375, 419, 381, 415, 453, 433, 382, 422,
     454, 383, 423, 436, 429, 461, 437, 469, 430, 462, 438, 431,
     444, 439, 471, 445, 477, 796, 482, 446, 478, 483, 447, 479,
     798, 497, 816, 486, 837, 492, 487, 500, 493, 812, 501, 820,
     494, 845, 502, 495, 508, 503, 822, 509, 828, 823, 855, 510,
     861, 901, 511, 830]
  , [     862, 867, 831, 863, 903, 881, 909, 870, 917, 876, 871, 884,
     877, 911, 885, 919, 878, 925, 886, 879, 892, 887, 931, 893,
     927, 965, 945, 894, 934, 966, 895, 935, 948, 941, 973, 949,
     981, 942, 974, 950, 943, 956, 951, 983, 957, 989]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 238,
    maskSum lsU (getMask i) = i + 34 := by decide

theorem M_ok : ∀ i ∈ Finset.range 238,
    maskSum lsU (getMask i) = i + 34 := by
  intro i hi
  have hi' : i < 238 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 34 ≤ n → n ≤ 271 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 34), ?_⟩
  have h := M_ok (n - 34) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 34 ≤ n → n + 34 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 34 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 34 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (34 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3791128
