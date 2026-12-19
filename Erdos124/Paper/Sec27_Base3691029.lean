import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 9, 10, 29}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 9, 10, 29}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `238` entries for the `10` smallest labels of the row; the remaining
`32` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·27 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3691029

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 9, 10, 29}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 27

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (10, 1),
   (3, 3), (29, 1), (6, 2), (3, 4), (9, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (10, 1),
   (3, 3), (29, 1), (6, 2), (3, 4), (9, 2),
   (10, 2), (6, 3), (3, 5), (3, 6), (9, 3),
   (29, 2), (10, 3), (6, 4), (3, 7), (3, 8),
   (9, 4), (6, 5), (10, 4), (3, 9), (29, 3),
   (6, 6), (3, 10), (9, 5), (10, 5), (3, 11),
   (6, 7), (3, 12), (9, 6), (29, 4), (10, 6),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 264 + 27 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     15, 23, 64, 33, 29, 65, 34, 30, 66, 35, 31, 67,
     37, 49, 69, 38, 50, 70, 39, 51, 71, 45, 53, 77,
     46, 54, 78, 47, 55, 79, 87, 61, 97, 93, 62, 98,
     94, 63, 99, 95, 157, 101, 113, 158, 102, 114, 159, 103,
     115, 177, 109, 117, 178, 110, 118, 179, 111, 119, 181, 205,
     125, 182, 206, 126]
  , [     183, 207, 127, 189, 225, 221, 190, 226, 222, 191, 227, 223,
     277, 229, 241, 278, 230, 242, 279, 231, 243, 285, 237, 245,
     286, 238, 246, 287, 239, 247, 305, 325, 253, 306, 326, 254,
     307, 327, 255, 309, 333, 302, 310, 334, 303, 311, 335, 343,
     317, 353, 349, 318, 354, 350, 319, 355, 351, 413, 357, 369,
     414, 358, 370, 415]
  , [     359, 371, 433, 365, 373, 434, 366, 374, 435, 367, 375, 437,
     461, 381, 438, 462, 382, 439, 463, 383, 445, 481, 477, 446,
     482, 478, 447, 483, 479, 789, 485, 497, 790, 486, 498, 791,
     487, 499, 797, 493, 501, 798, 494, 502, 799, 495, 503, 817,
     837, 509, 818, 838, 510, 819, 839, 511, 821, 845, 814, 822,
     846, 815, 823, 847]
  , [     855, 829, 865, 861, 830, 866, 862, 831, 867, 863, 925, 869,
     881, 926, 870, 882, 927, 871, 883, 945, 877, 885, 946, 878,
     886, 947, 879, 887, 949, 973, 893, 950, 974, 894, 951, 975,
     895, 957, 993, 989, 958, 994, 990, 959, 995, 991]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 238,
    maskSum lsU (getMask i) = i + 27 := by decide

theorem M_ok : ∀ i ∈ Finset.range 238,
    maskSum lsU (getMask i) = i + 27 := by
  intro i hi
  have hi' : i < 238 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 27 ≤ n → n ≤ 264 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 27), ?_⟩
  have h := M_ok (n - 27) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 27 ≤ n → n + 27 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 27 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 27 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (27 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3691029
