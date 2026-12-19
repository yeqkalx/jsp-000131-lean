import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 11, 12, 18}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 11, 12, 18}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `227` entries for the `10` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·64 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38111218

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 11, 12, 18}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 64

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (11, 1), (12, 1),
   (18, 1), (3, 3), (8, 2), (3, 4), (11, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (11, 1), (12, 1),
   (18, 1), (3, 3), (8, 2), (3, 4), (11, 2),
   (12, 2), (3, 5), (18, 2), (8, 3), (3, 6),
   (11, 3), (12, 3), (3, 7), (8, 4), (18, 3),
   (3, 8), (11, 4), (3, 9), (12, 4), (8, 5),
   (3, 10), (18, 4), (11, 5), (3, 11), (12, 5),
   (8, 6), (3, 12), (3, 13), (11, 6), (18, 5),
   (8, 7), (12, 6), (3, 14), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 290 + 64 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     106, 103, 116, 94, 109, 117, 95, 121, 130, 110, 118, 131,
     111, 119, 137, 123, 125, 134, 160, 138, 135, 126, 139, 141,
     127, 258, 153, 164, 142, 150, 165, 143, 151, 177, 155, 157,
     196, 170, 167, 180, 158, 173, 181, 159, 185, 224, 174, 182,
     212, 175, 183, 213, 187, 189, 228, 206, 214, 229, 190, 215,
     241, 191, 221, 302]
  , [     234, 231, 244, 222, 237, 245, 223, 249, 334, 238, 246, 318,
     239, 247, 319, 251, 253, 362, 359, 372, 350, 254, 373, 351,
     255, 386, 366, 374, 387, 367, 375, 393, 379, 381, 390, 416,
     394, 391, 382, 395, 397, 383, 559, 409, 420, 398, 406, 421,
     399, 407, 433, 411, 413, 452, 426, 423, 436, 414, 429, 437,
     415, 441, 480, 430]
  , [     438, 468, 431, 439, 469, 443, 445, 484, 462, 470, 485, 446,
     471, 497, 447, 477, 653, 490, 487, 500, 478, 493, 501, 479,
     505, 663, 494, 502, 669, 495, 503, 679, 507, 509, 685, 693,
     671, 697, 510, 686, 694, 511, 687, 695, 725, 699, 701, 740,
     718, 726, 741, 702, 727, 753, 703, 733, 814, 746, 743, 756,
     734, 749, 757, 735]
  , [     761, 846, 750, 758, 830, 751, 759, 831, 763, 765, 874, 871,
     884, 862, 766, 885, 863, 767, 898, 878, 886, 899, 879, 887,
     905, 891, 893, 902, 928, 906, 903, 894, 907, 909, 895]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 227,
    maskSum lsU (getMask i) = i + 64 := by decide

theorem M_ok : ∀ i ∈ Finset.range 227,
    maskSum lsU (getMask i) = i + 64 := by
  intro i hi
  have hi' : i < 227 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 64 ≤ n → n ≤ 290 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 64), ?_⟩
  have h := M_ok (n - 64) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 64 ≤ n → n + 64 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 64 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 64 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (64 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base38111218
