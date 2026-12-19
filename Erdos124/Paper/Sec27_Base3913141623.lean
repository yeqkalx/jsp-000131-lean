import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 9, 13, 14, 16, 23}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 9, 13, 14, 16, 23}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `227` entries for the `10` smallest labels of the row; the remaining
`34` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·25 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3913141623

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 9, 13, 14, 16, 23}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 25

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (13, 1), (14, 1),
   (16, 1), (23, 1), (3, 3), (3, 4), (9, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (13, 1), (14, 1),
   (16, 1), (23, 1), (3, 3), (3, 4), (9, 2),
   (13, 2), (14, 2), (3, 5), (16, 2), (23, 2),
   (3, 6), (9, 3), (3, 7), (13, 3), (14, 3),
   (16, 3), (3, 8), (9, 4), (23, 3), (3, 9),
   (13, 4), (14, 4), (3, 10), (9, 5), (16, 4),
   (3, 11), (23, 4), (13, 5), (3, 12), (9, 6),
   (14, 5), (16, 5), (3, 13), (3, 14), (9, 7),
   (13, 6), (23, 5), (14, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 251 + 25 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     11, 19, 24, 35, 40, 25, 14, 22, 49, 15, 23, 26,
     39, 42, 27, 81, 43, 51, 56, 71, 30, 57, 46, 31,
     83, 47, 55, 58, 89, 78, 59, 113, 79, 87, 90, 103,
     62, 91, 154, 63, 115, 120, 209, 94, 121, 110, 95, 158,
     111, 119, 122, 211, 175, 123, 186, 217, 206, 187, 241, 126,
     215, 218, 127, 190]
  , [     219, 258, 191, 243, 248, 264, 222, 249, 238, 223, 262, 239,
     247, 250, 266, 274, 251, 267, 275, 280, 291, 296, 254, 270,
     278, 255, 271, 279, 282, 295, 298, 283, 337, 299, 307, 312,
     327, 286, 313, 302, 287, 339, 303, 311, 314, 345, 334, 315,
     369, 335, 343, 346, 359, 318, 347, 410, 319, 371, 376, 465,
     350, 377, 366, 351]
  , [     414, 367, 375, 378, 467, 431, 379, 442, 473, 462, 443, 497,
     382, 471, 474, 383, 446, 475, 770, 447, 499, 504, 776, 478,
     505, 494, 479, 774, 495, 503, 506, 778, 786, 507, 779, 787,
     792, 803, 808, 510, 782, 790, 511, 783, 791, 794, 807, 810,
     795, 849, 811, 819, 824, 839, 798, 825, 814, 799, 851, 815,
     823, 826, 857, 846]
  , [     827, 881, 847, 855, 858, 871, 830, 859, 922, 831, 883, 888,
     977, 862, 889, 878, 863, 926, 879, 887, 890, 979, 943, 891,
     954, 985, 974, 955, 1009, 894, 983, 986, 895, 958, 987]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 227,
    maskSum lsU (getMask i) = i + 25 := by decide

theorem M_ok : ∀ i ∈ Finset.range 227,
    maskSum lsU (getMask i) = i + 25 := by
  intro i hi
  have hi' : i < 227 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 25 ≤ n → n ≤ 251 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 25), ?_⟩
  have h := M_ok (n - 25) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 25 ≤ n → n + 25 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 25 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 25 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (25 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3913141623
