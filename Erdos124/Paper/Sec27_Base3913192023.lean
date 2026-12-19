import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 9, 13, 19, 20, 23}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 9, 13, 19, 20, 23}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `236` entries for the `10` smallest labels of the row; the remaining
`33` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·25 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3913192023

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 9, 13, 19, 20, 23}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 25

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (13, 1), (19, 1),
   (20, 1), (23, 1), (3, 3), (3, 4), (9, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (13, 1), (19, 1),
   (20, 1), (23, 1), (3, 3), (3, 4), (9, 2),
   (13, 2), (3, 5), (19, 2), (20, 2), (23, 2),
   (3, 6), (9, 3), (3, 7), (13, 3), (3, 8),
   (9, 4), (19, 3), (20, 3), (23, 3), (3, 9),
   (13, 4), (3, 10), (9, 5), (19, 4), (20, 4),
   (3, 11), (23, 4), (13, 5), (3, 12), (9, 6),
   (3, 13), (19, 5), (20, 5), (3, 14), (9, 7),
   (13, 6), (23, 5), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 260 + 25 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     11, 65, 128, 18, 34, 129, 14, 24, 40, 15, 25, 41,
     22, 38, 48, 23, 26, 42, 96, 27, 43, 97, 160, 50,
     138, 30, 46, 56, 31, 47, 57, 104, 54, 89, 105, 55,
     58, 112, 87, 59, 106, 176, 91, 107, 170, 62, 114, 171,
     63, 110, 120, 95, 111, 121, 184, 118, 175, 185, 119, 122,
     217, 233, 123, 186]
  , [     240, 215, 187, 234, 126, 219, 235, 127, 190, 242, 262, 191,
     238, 248, 223, 239, 249, 267, 246, 384, 274, 247, 250, 270,
     280, 251, 271, 281, 297, 278, 294, 254, 279, 282, 255, 352,
     283, 299, 353, 416, 306, 394, 286, 302, 312, 287, 303, 313,
     360, 310, 345, 361, 311, 314, 368, 343, 315, 362, 432, 347,
     363, 426, 318, 370]
  , [     427, 319, 366, 376, 351, 367, 377, 440, 374, 431, 441, 375,
     378, 473, 489, 379, 442, 496, 471, 443, 490, 382, 475, 491,
     383, 446, 498, 774, 447, 494, 504, 479, 495, 505, 779, 502,
     896, 786, 503, 506, 782, 792, 507, 783, 793, 809, 790, 806,
     510, 791, 794, 511, 864, 795, 811, 865, 928, 818, 906, 798,
     814, 824, 799, 815]
  , [     825, 872, 822, 857, 873, 823, 826, 880, 855, 827, 874, 944,
     859, 875, 938, 830, 882, 939, 831, 878, 888, 863, 879, 889,
     952, 886, 943, 953, 887, 890, 985, 1001, 891, 954, 1008, 983,
     955, 1002, 894, 987, 1003, 895, 958, 1010]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 236,
    maskSum lsU (getMask i) = i + 25 := by decide

theorem M_ok : ∀ i ∈ Finset.range 236,
    maskSum lsU (getMask i) = i + 25 := by
  intro i hi
  have hi' : i < 236 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 25 ≤ n → n ≤ 260 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base3913192023
