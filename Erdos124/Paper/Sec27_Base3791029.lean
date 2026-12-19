import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 10, 29}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 10, 29}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `238` entries for the `10` smallest labels of the row; the remaining
`31` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·34 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791029

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 10, 29}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 34

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (10, 1),
   (3, 3), (29, 1), (7, 2), (3, 4), (9, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (10, 1),
   (3, 3), (29, 1), (7, 2), (3, 4), (9, 2),
   (10, 2), (3, 5), (7, 3), (3, 6), (9, 3),
   (29, 2), (10, 3), (3, 7), (7, 4), (3, 8),
   (9, 4), (10, 4), (7, 5), (3, 9), (29, 3),
   (3, 10), (9, 5), (10, 5), (7, 6), (3, 11),
   (3, 12), (9, 6), (29, 4), (7, 7), (10, 6),
   (3, 13), (3, 14), (9, 7), (7, 8), (10, 7),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 271 + 34 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     34, 30, 36, 35, 31, 37, 49, 69, 81, 38, 50, 44,
     39, 51, 45, 53, 77, 85, 46, 54, 78, 47, 55, 79,
     61, 97, 93, 133, 62, 98, 94, 63, 99, 95, 101, 113,
     141, 149, 102, 114, 108, 103, 115, 109, 117, 161, 157, 110,
     118, 162, 111, 119, 163, 125, 165, 177, 197, 126, 166, 178,
     127, 167, 179, 173]
  , [     181, 205, 213, 174, 182, 206, 175, 183, 207, 189, 225, 221,
     279, 190, 226, 222, 191, 227, 223, 229, 241, 287, 293, 230,
     242, 236, 231, 243, 237, 245, 307, 301, 238, 246, 341, 239,
     247, 334, 253, 311, 335, 317, 254, 349, 389, 255, 354, 350,
     319, 355, 351, 357, 369, 397, 405, 358, 370, 364, 359, 371,
     365, 373, 417, 413]
  , [     366, 374, 418, 367, 375, 419, 381, 421, 433, 453, 382, 422,
     434, 383, 423, 435, 429, 437, 461, 469, 430, 438, 462, 431,
     439, 463, 445, 481, 477, 791, 446, 482, 478, 447, 483, 479,
     485, 497, 799, 805, 486, 498, 492, 487, 499, 493, 501, 819,
     813, 494, 502, 853, 495, 503, 846, 509, 823, 847, 829, 510,
     861, 901, 511, 866]
  , [     862, 831, 867, 863, 869, 881, 909, 917, 870, 882, 876, 871,
     883, 877, 885, 929, 925, 878, 886, 930, 879, 887, 931, 893,
     933, 945, 965, 894, 934, 946, 895, 935, 947, 941, 949, 973,
     981, 942, 950, 974, 943, 951, 975, 957, 993, 989]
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

end Erdos124.Paper.Base3791029
