import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 9, 11, 29}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 9, 11, 29}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `217` entries for the `10` smallest labels of the row; the remaining
`31` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·38 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3691129

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 9, 11, 29}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 38

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (11, 1),
   (3, 3), (29, 1), (6, 2), (3, 4), (9, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (11, 1),
   (3, 3), (29, 1), (6, 2), (3, 4), (9, 2),
   (11, 2), (6, 3), (3, 5), (3, 6), (9, 3),
   (29, 2), (6, 4), (11, 3), (3, 7), (3, 8),
   (9, 4), (6, 5), (11, 4), (3, 9), (29, 3),
   (6, 6), (3, 10), (9, 5), (11, 5), (3, 11),
   (6, 7), (3, 12), (9, 6), (29, 4), (3, 13),
   (6, 8), (11, 6), (3, 14), (9, 7), (6, 9),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 254 + 38 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     31, 37, 80, 49, 38, 81, 50, 39, 82, 51, 45, 83,
     53, 46, 85, 54, 47, 86, 55, 141, 87, 61, 142, 93,
     62, 143, 94, 63, 161, 95, 101, 162, 113, 102, 163, 114,
     103, 165, 115, 109, 166, 117, 110, 167, 118, 111, 173, 119,
     181, 174, 125, 182, 175, 126, 183, 261, 127, 189, 262, 221,
     190, 263, 222, 191]
  , [     269, 223, 229, 270, 241, 230, 271, 242, 231, 289, 243, 237,
     290, 245, 238, 291, 246, 239, 293, 247, 305, 294, 253, 306,
     295, 254, 307, 301, 255, 309, 302, 341, 310, 303, 342, 311,
     397, 343, 317, 398, 349, 318, 399, 350, 319, 417, 351, 357,
     418, 369, 358, 419, 370, 359, 421, 371, 365, 422, 373, 366,
     423, 374, 367, 429]
  , [     375, 437, 430, 381, 438, 431, 382, 439, 773, 383, 445, 774,
     477, 446, 775, 478, 447, 781, 479, 485, 782, 497, 486, 783,
     498, 487, 801, 499, 493, 802, 501, 494, 803, 502, 495, 805,
     503, 817, 806, 509, 818, 807, 510, 819, 813, 511, 821, 814,
     853, 822, 815, 854, 823, 909, 855, 829, 910, 861, 830, 911,
     862, 831, 929, 863]
  , [     869, 930, 881, 870, 931, 882, 871, 933, 883, 877, 934, 885,
     878, 935, 886, 879, 941, 887, 949, 942, 893, 950, 943, 894,
     951]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 217,
    maskSum lsU (getMask i) = i + 38 := by decide

theorem M_ok : ∀ i ∈ Finset.range 217,
    maskSum lsU (getMask i) = i + 38 := by
  intro i hi
  have hi' : i < 217 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 38 ≤ n → n ≤ 254 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 38), ?_⟩
  have h := M_ok (n - 38) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 38 ≤ n → n + 38 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 38 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 38 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (38 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3691129
