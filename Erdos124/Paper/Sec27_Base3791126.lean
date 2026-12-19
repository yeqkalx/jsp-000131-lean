import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 11, 26}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 11, 26}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `240` entries for the `10` smallest labels of the row; the remaining
`31` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·32 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791126

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 11, 26}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 32

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (11, 1),
   (26, 1), (3, 3), (7, 2), (3, 4), (9, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (11, 1),
   (26, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (11, 2), (3, 5), (7, 3), (26, 2), (3, 6),
   (9, 3), (11, 3), (3, 7), (7, 4), (3, 8),
   (9, 4), (11, 4), (7, 5), (26, 3), (3, 9),
   (3, 10), (9, 5), (7, 6), (11, 5), (3, 11),
   (26, 4), (3, 12), (9, 6), (7, 7), (3, 13),
   (11, 6), (3, 14), (9, 7), (7, 8), (26, 5),
   (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 271 + 32 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     29, 34, 66, 36, 30, 48, 37, 31, 49, 81, 38, 70,
     44, 39, 52, 45, 77, 53, 85, 46, 78, 54, 47, 60,
     55, 87, 61, 93, 98, 133, 62, 94, 112, 63, 95, 113,
     135, 102, 141, 108, 103, 116, 109, 160, 117, 143, 110, 151,
     118, 111, 124, 119, 164, 125, 176, 165, 159, 126, 209, 166,
     127, 172, 167, 180]
  , [     173, 205, 181, 213, 174, 206, 182, 175, 188, 183, 215, 189,
     221, 226, 284, 190, 222, 240, 191, 223, 241, 286, 230, 293,
     236, 231, 244, 237, 326, 245, 295, 238, 301, 246, 239, 252,
     247, 334, 253, 303, 316, 311, 254, 317, 349, 255, 389, 318,
     350, 368, 319, 351, 369, 391, 358, 397, 364, 359, 372, 365,
     416, 373, 399, 366]
  , [     407, 374, 367, 380, 375, 420, 381, 432, 421, 415, 382, 465,
     422, 383, 428, 423, 436, 429, 461, 437, 469, 430, 462, 438,
     431, 444, 439, 471, 445, 477, 482, 796, 446, 478, 496, 447,
     479, 497, 798, 486, 805, 492, 487, 500, 493, 838, 501, 807,
     494, 813, 502, 495, 508, 503, 846, 509, 815, 828, 823, 510,
     829, 861, 511, 901]
  , [     830, 862, 880, 831, 863, 881, 903, 870, 909, 876, 871, 884,
     877, 928, 885, 911, 878, 919, 886, 879, 892, 887, 932, 893,
     944, 933, 927, 894, 977, 934, 895, 940, 935, 948, 941, 973,
     949, 981, 942, 974, 950, 943, 956, 951, 983, 957, 989, 994]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 240,
    maskSum lsU (getMask i) = i + 32 := by decide

theorem M_ok : ∀ i ∈ Finset.range 240,
    maskSum lsU (getMask i) = i + 32 := by
  intro i hi
  have hi' : i < 240 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 32 ≤ n → n ≤ 271 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 32), ?_⟩
  have h := M_ok (n - 32) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 32 ≤ n → n + 32 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 32 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 32 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (32 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3791126
