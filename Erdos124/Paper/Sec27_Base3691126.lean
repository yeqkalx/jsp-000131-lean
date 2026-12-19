import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 9, 11, 26}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 9, 11, 26}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `220` entries for the `10` smallest labels of the row; the remaining
`32` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·35 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3691126

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 9, 11, 26}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 35

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (11, 1),
   (26, 1), (3, 3), (6, 2), (3, 4), (9, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (11, 1),
   (26, 1), (3, 3), (6, 2), (3, 4), (9, 2),
   (11, 2), (6, 3), (3, 5), (26, 2), (3, 6),
   (9, 3), (6, 4), (11, 3), (3, 7), (3, 8),
   (9, 4), (6, 5), (11, 4), (26, 3), (3, 9),
   (6, 6), (3, 10), (9, 5), (11, 5), (3, 11),
   (6, 7), (26, 4), (3, 12), (9, 6), (3, 13),
   (6, 8), (11, 6), (3, 14), (9, 7), (6, 9),
   (26, 5), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 254 + 35 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     30, 67, 48, 31, 69, 49, 38, 70, 50, 39, 71, 51,
     45, 77, 53, 46, 78, 54, 47, 79, 55, 87, 141, 61,
     93, 142, 62, 94, 143, 63, 95, 193, 113, 102, 194, 114,
     103, 195, 115, 109, 197, 117, 110, 198, 118, 111, 199, 119,
     173, 205, 125, 174, 206, 126, 175, 207, 127, 215, 261, 189,
     221, 262, 190, 222]
  , [     263, 191, 223, 269, 241, 230, 270, 242, 231, 271, 243, 237,
     321, 245, 238, 322, 246, 239, 323, 247, 287, 325, 253, 294,
     326, 254, 295, 327, 255, 301, 333, 309, 302, 334, 310, 303,
     335, 311, 343, 397, 317, 349, 398, 318, 350, 399, 319, 351,
     449, 369, 358, 450, 370, 359, 451, 371, 365, 453, 373, 366,
     454, 374, 367, 455]
  , [     375, 429, 461, 381, 430, 462, 382, 431, 463, 383, 471, 773,
     445, 477, 774, 446, 478, 775, 447, 479, 781, 497, 486, 782,
     498, 487, 783, 499, 493, 833, 501, 494, 834, 502, 495, 835,
     503, 799, 837, 509, 806, 838, 510, 807, 839, 511, 813, 845,
     821, 814, 846, 822, 815, 847, 823, 855, 909, 829, 861, 910,
     830, 862, 911, 831]
  , [     863, 961, 881, 870, 962, 882, 871, 963, 883, 877, 965, 885,
     878, 966, 886, 879, 967, 887, 941, 973, 893, 942, 974, 894,
     943, 975, 895, 983]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 220,
    maskSum lsU (getMask i) = i + 35 := by decide

theorem M_ok : ∀ i ∈ Finset.range 220,
    maskSum lsU (getMask i) = i + 35 := by
  intro i hi
  have hi' : i < 220 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 35 ≤ n → n ≤ 254 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 35), ?_⟩
  have h := M_ok (n - 35) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 35 ≤ n → n + 35 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 35 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 35 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (35 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3691126
