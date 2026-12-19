import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 8, 20, 24, 25}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 8, 20, 24, 25}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `152` entries for the `10` smallest labels of the row; the remaining
`33` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·52 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base458202425

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 8, 20, 24, 25}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 52

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (4, 2), (20, 1),
   (24, 1), (5, 2), (25, 1), (4, 3), (8, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (4, 2), (20, 1),
   (24, 1), (5, 2), (25, 1), (4, 3), (8, 2),
   (5, 3), (4, 4), (20, 2), (8, 3), (24, 2),
   (5, 4), (25, 2), (4, 5), (5, 5), (4, 6),
   (8, 4), (20, 3), (24, 3), (5, 6), (25, 3),
   (4, 7), (8, 5), (4, 8), (5, 7), (20, 4),
   (4, 9), (8, 6), (24, 4), (5, 8), (25, 4),
   (4, 10), (5, 9), (8, 7), (20, 5), (4, 11),
   (24, 5), (5, 10), (25, 5)]

theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide

theorem D₀_nonempty : D₀.Nonempty := by decide

theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ 12 := by decide

theorem bound_Y : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < Y → p.2 < 12 := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ 12 ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)
  have := pow_ge p.1 h1
  unfold labelWeight at h3
  omega

theorem labelsBelow_Y : labelsBelow D₀ 1 Y =
    (D₀ ×ˢ Finset.range 12).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < Y) :=
  labelsBelow_eq_of_range bound_Y (by decide)

theorem labelsBelow_eq : labelsBelow D₀ 1 Y = lsAll.toFinset := by
  rw [labelsBelow_Y]; decide

theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ 1 Y := by
  rw [labelsBelow_eq]; decide

theorem lsU_nodup : lsU.Nodup := by decide

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 203 + 52 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     45, 31, 78, 194, 53, 47, 79, 195, 56, 55, 87, 198,
     57, 58, 90, 199, 60, 59, 91, 202, 61, 62, 94, 203,
     261, 63, 95, 206, 264, 117, 111, 207, 265, 120, 119, 215,
     268, 121, 122, 218, 269, 124, 123, 219, 277, 125, 126, 222,
     280, 279, 127, 223, 281, 282, 245, 239, 284, 283, 248, 247,
     285, 286, 249, 250]
  , [     301, 287, 252, 251, 309, 303, 253, 254, 312, 311, 343, 255,
     313, 314, 346, 455, 316, 315, 347, 458, 317, 318, 350, 459,
     773, 319, 351, 462, 776, 373, 367, 463, 777, 376, 375, 471,
     780, 377, 378, 474, 781, 380, 379, 475, 789, 381, 382, 478,
     792, 791, 383, 479, 793, 794, 501, 495, 796, 795, 504, 503,
     797, 798, 505, 506]
  , [     813, 799, 508, 507, 821, 815, 509, 510, 824, 823, 855, 511,
     825, 826, 858, 967, 828, 827, 859, 970, 829, 830, 862, 971]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 152,
    maskSum lsU (getMask i) = i + 52 := by decide

theorem M_ok : ∀ i ∈ Finset.range 152,
    maskSum lsU (getMask i) = i + 52 := by
  intro i hi
  have hi' : i < 152 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 52 ≤ n → n ≤ 203 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 52), ?_⟩
  have h := M_ok (n - 52) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 52 ≤ n → n + 52 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 52 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 52 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (52 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base458202425
