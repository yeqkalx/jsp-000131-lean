import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 9, 10, 28}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 9, 10, 28}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `219` entries for the `10` smallest labels of the row; the remaining
`32` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·36 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3691028

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 9, 10, 28}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 36

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (10, 1),
   (3, 3), (28, 1), (6, 2), (3, 4), (9, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (10, 1),
   (3, 3), (28, 1), (6, 2), (3, 4), (9, 2),
   (10, 2), (6, 3), (3, 5), (3, 6), (9, 3),
   (28, 2), (10, 3), (6, 4), (3, 7), (3, 8),
   (9, 4), (6, 5), (10, 4), (3, 9), (28, 3),
   (6, 6), (3, 10), (9, 5), (10, 5), (3, 11),
   (6, 7), (3, 12), (9, 6), (28, 4), (10, 6),
   (3, 13), (6, 8), (3, 14), (9, 7), (10, 7),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 254 + 36 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     35, 31, 80, 37, 49, 81, 38, 50, 82, 39, 51, 83,
     45, 53, 85, 46, 54, 86, 47, 55, 87, 141, 61, 93,
     142, 62, 94, 143, 63, 95, 161, 101, 113, 162, 102, 114,
     163, 103, 115, 165, 109, 117, 166, 110, 118, 167, 111, 119,
     173, 181, 125, 174, 182, 126, 175, 183, 127, 261, 189, 221,
     262, 190, 222, 263]
  , [     191, 223, 269, 229, 241, 270, 230, 242, 271, 231, 243, 289,
     237, 245, 290, 238, 246, 291, 239, 247, 293, 305, 253, 294,
     306, 254, 295, 307, 255, 301, 309, 341, 302, 310, 342, 303,
     311, 343, 397, 317, 349, 398, 318, 350, 399, 319, 351, 417,
     357, 369, 418, 358, 370, 419, 359, 371, 421, 365, 373, 422,
     366, 374, 423, 367]
  , [     375, 429, 437, 381, 430, 438, 382, 431, 439, 383, 773, 445,
     477, 774, 446, 478, 775, 447, 479, 781, 485, 497, 782, 486,
     498, 783, 487, 499, 801, 493, 501, 802, 494, 502, 803, 495,
     503, 805, 817, 509, 806, 818, 510, 807, 819, 511, 813, 821,
     853, 814, 822, 854, 815, 823, 855, 909, 829, 861, 910, 830,
     862, 911, 831, 863]
  , [     929, 869, 881, 930, 870, 882, 931, 871, 883, 933, 877, 885,
     934, 878, 886, 935, 879, 887, 941, 949, 893, 942, 950, 894,
     943, 951, 895]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 219,
    maskSum lsU (getMask i) = i + 36 := by decide

theorem M_ok : ∀ i ∈ Finset.range 219,
    maskSum lsU (getMask i) = i + 36 := by
  intro i hi
  have hi' : i < 219 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 36 ≤ n → n ≤ 254 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base3691028
