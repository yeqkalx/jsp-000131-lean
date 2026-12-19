import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 10, 17}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 10, 17}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `192` entries for the `10` smallest labels of the row; the remaining
`32` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·51 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791017

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 10, 17}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 51

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (10, 1),
   (17, 1), (3, 3), (7, 2), (3, 4), (9, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (10, 1),
   (17, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (10, 2), (3, 5), (17, 2), (7, 3), (3, 6),
   (9, 3), (10, 3), (3, 7), (7, 4), (17, 3),
   (3, 8), (9, 4), (10, 4), (7, 5), (3, 9),
   (3, 10), (9, 5), (17, 4), (10, 5), (7, 6),
   (3, 11), (3, 12), (9, 6), (7, 7), (10, 6),
   (17, 5), (3, 13), (3, 14), (9, 7), (7, 8),
   (10, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 242 + 51 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     98, 62, 86, 99, 63, 87, 113, 93, 131, 102, 114, 94,
     103, 115, 95, 117, 140, 135, 110, 118, 149, 111, 119, 142,
     125, 163, 143, 151, 126, 157, 256, 127, 178, 158, 167, 179,
     159, 181, 209, 260, 174, 182, 210, 175, 183, 211, 189, 213,
     268, 226, 190, 214, 227, 191, 215, 241, 221, 291, 230, 242,
     222, 231, 243, 223]
  , [     245, 286, 295, 238, 246, 309, 239, 247, 302, 253, 338, 303,
     311, 254, 317, 341, 255, 354, 318, 342, 355, 319, 343, 369,
     349, 387, 358, 370, 350, 359, 371, 351, 373, 396, 391, 366,
     374, 405, 367, 375, 398, 381, 419, 399, 407, 382, 413, 768,
     383, 434, 414, 423, 435, 415, 437, 465, 772, 430, 438, 466,
     431, 439, 467, 445]
  , [     469, 780, 482, 446, 470, 483, 447, 471, 497, 477, 803, 486,
     498, 478, 487, 499, 479, 501, 798, 807, 494, 502, 821, 495,
     503, 814, 509, 850, 815, 823, 510, 829, 853, 511, 866, 830,
     854, 867, 831, 855, 881, 861, 899, 870, 882, 862, 871, 883,
     863, 885, 908, 903, 878, 886, 917, 879, 887, 910, 893, 931,
     911, 919, 894, 925]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 192,
    maskSum lsU (getMask i) = i + 51 := by decide

theorem M_ok : ∀ i ∈ Finset.range 192,
    maskSum lsU (getMask i) = i + 51 := by
  intro i hi
  have hi' : i < 192 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 51 ≤ n → n ≤ 242 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 51), ?_⟩
  have h := M_ok (n - 51) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 51 ≤ n → n + 51 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 51 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 51 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (51 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3791017
