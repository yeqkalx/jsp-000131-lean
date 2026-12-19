import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 10, 11, 13}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 10, 11, 13}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `216` entries for the `10` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·77 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base45101113

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 10, 11, 13}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 77

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (10, 1), (11, 1), (13, 1),
   (4, 2), (5, 2), (4, 3), (10, 2), (11, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (10, 1), (11, 1), (13, 1),
   (4, 2), (5, 2), (4, 3), (10, 2), (11, 2),
   (5, 3), (13, 2), (4, 4), (5, 4), (10, 3),
   (4, 5), (11, 3), (13, 3), (5, 5), (4, 6),
   (10, 4), (11, 4), (5, 6), (4, 7), (13, 4),
   (4, 8), (5, 7), (10, 5), (11, 5), (4, 9),
   (13, 5), (5, 8), (10, 6), (4, 10), (11, 6),
   (5, 9), (4, 11), (13, 6), (5, 10), (10, 7)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 292 + 77 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     144, 133, 125, 126, 145, 146, 135, 127, 140, 147, 148, 152,
     141, 142, 149, 150, 154, 143, 166, 151, 155, 156, 167, 171,
     172, 157, 158, 184, 173, 174, 159, 182, 186, 175, 211, 183,
     187, 188, 206, 213, 214, 189, 190, 230, 215, 219, 191, 231,
     235, 236, 221, 222, 248, 237, 238, 223, 246, 250, 239, 299,
     247, 251, 252, 312]
  , [     301, 302, 253, 254, 314, 303, 339, 255, 315, 316, 334, 341,
     342, 317, 318, 358, 343, 347, 319, 359, 363, 364, 349, 350,
     376, 365, 366, 351, 374, 378, 367, 590, 375, 379, 380, 574,
     400, 389, 381, 382, 401, 402, 391, 383, 396, 403, 404, 408,
     397, 398, 405, 406, 410, 399, 422, 407, 411, 412, 423, 427,
     428, 413, 414, 440]
  , [     429, 430, 415, 438, 442, 431, 467, 439, 443, 444, 462, 469,
     470, 445, 446, 486, 471, 475, 447, 487, 491, 492, 477, 478,
     504, 493, 494, 479, 502, 506, 495, 718, 503, 507, 508, 702,
     742, 727, 509, 510, 743, 747, 748, 511, 734, 760, 749, 750,
     735, 758, 762, 751, 811, 759, 763, 764, 824, 813, 814, 765,
     766, 826, 815, 851]
  , [     767, 827, 828, 846, 853, 854, 829, 830, 870, 855, 859, 831,
     871, 875, 876, 861, 862, 888, 877, 878, 863, 886, 890, 879]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 216,
    maskSum lsU (getMask i) = i + 77 := by decide

theorem M_ok : ∀ i ∈ Finset.range 216,
    maskSum lsU (getMask i) = i + 77 := by
  intro i hi
  have hi' : i < 216 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 77 ≤ n → n ≤ 292 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 77), ?_⟩
  have h := M_ok (n - 77) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 77 ≤ n → n + 77 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 77 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 77 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (77 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base45101113
