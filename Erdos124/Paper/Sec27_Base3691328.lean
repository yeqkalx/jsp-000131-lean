import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 9, 13, 28}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 9, 13, 28}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `216` entries for the `10` smallest labels of the row; the remaining
`31` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·39 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3691328

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 9, 13, 28}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 39

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (13, 1),
   (3, 3), (28, 1), (6, 2), (3, 4), (9, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (13, 1),
   (3, 3), (28, 1), (6, 2), (3, 4), (9, 2),
   (13, 2), (6, 3), (3, 5), (3, 6), (9, 3),
   (28, 2), (6, 4), (3, 7), (13, 3), (3, 8),
   (9, 4), (6, 5), (3, 9), (28, 3), (13, 4),
   (6, 6), (3, 10), (9, 5), (3, 11), (6, 7),
   (13, 5), (3, 12), (9, 6), (28, 4), (3, 13),
   (6, 8), (3, 14), (9, 7), (13, 6), (6, 9),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 254 + 39 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     37, 31, 80, 38, 49, 81, 39, 50, 82, 45, 51, 83,
     46, 53, 85, 47, 54, 86, 141, 55, 87, 142, 61, 93,
     143, 62, 94, 161, 63, 95, 162, 102, 113, 163, 103, 114,
     165, 109, 115, 166, 110, 117, 167, 111, 118, 173, 179, 119,
     174, 181, 125, 175, 182, 126, 261, 183, 127, 262, 189, 221,
     263, 190, 222, 269]
  , [     191, 223, 270, 230, 241, 271, 231, 242, 289, 237, 243, 290,
     238, 245, 291, 239, 246, 293, 287, 247, 294, 305, 253, 295,
     306, 254, 301, 307, 255, 302, 309, 341, 303, 310, 342, 397,
     311, 343, 398, 317, 349, 399, 318, 350, 417, 319, 351, 418,
     358, 369, 419, 359, 370, 421, 365, 371, 422, 366, 373, 423,
     367, 374, 429, 435]
  , [     375, 430, 437, 381, 431, 438, 382, 773, 439, 383, 774, 445,
     477, 775, 446, 478, 781, 447, 479, 782, 486, 497, 783, 487,
     498, 801, 493, 499, 802, 494, 501, 803, 495, 502, 805, 799,
     503, 806, 817, 509, 807, 818, 510, 813, 819, 511, 814, 821,
     853, 815, 822, 854, 909, 823, 855, 910, 829, 861, 911, 830,
     862, 929, 831, 863]
  , [     930, 870, 881, 931, 871, 882, 933, 877, 883, 934, 878, 885,
     935, 879, 886, 941, 947, 887, 942, 949, 893, 943, 950, 894]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 216,
    maskSum lsU (getMask i) = i + 39 := by decide

theorem M_ok : ∀ i ∈ Finset.range 216,
    maskSum lsU (getMask i) = i + 39 := by
  intro i hi
  have hi' : i < 216 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 39 ≤ n → n ≤ 254 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 39), ?_⟩
  have h := M_ok (n - 39) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 39 ≤ n → n + 39 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 39 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 39 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (39 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3691328
