import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 12, 13, 16, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 12, 13, 16, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `244` entries for the `10` smallest labels of the row; the remaining
`33` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·28 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4512131619

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 12, 13, 16, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 28

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (12, 1), (13, 1), (4, 2),
   (16, 1), (19, 1), (5, 2), (4, 3), (5, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (12, 1), (13, 1), (4, 2),
   (16, 1), (19, 1), (5, 2), (4, 3), (5, 3),
   (12, 2), (13, 2), (4, 4), (16, 2), (19, 2),
   (5, 4), (4, 5), (12, 3), (13, 3), (5, 5),
   (4, 6), (16, 3), (19, 3), (5, 6), (4, 7),
   (12, 4), (13, 4), (4, 8), (16, 4), (5, 7),
   (19, 4), (12, 5), (4, 9), (13, 5), (5, 8),
   (4, 10), (16, 5), (5, 9), (19, 5), (12, 6),
   (4, 11), (13, 6), (5, 10)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 271 + 28 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     20, 13, 14, 68, 21, 22, 15, 69, 49, 23, 27, 81,
     71, 28, 134, 138, 52, 29, 30, 84, 53, 54, 31, 85,
     86, 55, 59, 113, 87, 60, 150, 143, 92, 61, 62, 116,
     93, 94, 63, 117, 118, 95, 157, 158, 119, 123, 182, 159,
     124, 214, 183, 187, 125, 126, 188, 320, 273, 127, 189, 190,
     244, 221, 222, 191]
  , [     245, 246, 223, 324, 277, 247, 251, 325, 305, 252, 283, 337,
     327, 253, 254, 394, 308, 285, 255, 340, 309, 310, 287, 341,
     342, 311, 315, 369, 343, 316, 406, 399, 348, 317, 318, 372,
     349, 350, 319, 373, 374, 351, 413, 414, 375, 379, 438, 415,
     380, 470, 439, 443, 381, 382, 444, 523, 577, 383, 445, 446,
     500, 477, 478, 447]
  , [     501, 502, 479, 527, 581, 503, 507, 539, 593, 508, 540, 646,
     650, 509, 510, 542, 596, 565, 511, 543, 597, 598, 567, 571,
     625, 599, 572, 662, 655, 604, 573, 574, 628, 605, 606, 575,
     629, 630, 607, 669, 670, 631, 635, 694, 671, 636, 726, 695,
     699, 637, 638, 700, 832, 785, 639, 701, 702, 756, 733, 734,
     703, 757, 758, 735]
  , [     836, 789, 759, 763, 837, 817, 764, 795, 849, 839, 765, 766,
     906, 820, 797, 767, 852, 821, 822, 799, 853, 854, 823, 827,
     881, 855, 828, 918, 911, 860, 829, 830, 884, 861, 862, 831,
     885, 886, 863, 925, 926, 887, 891, 950, 927, 892, 982, 951,
     955, 893, 894, 956]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 244,
    maskSum lsU (getMask i) = i + 28 := by decide

theorem M_ok : ∀ i ∈ Finset.range 244,
    maskSum lsU (getMask i) = i + 28 := by
  intro i hi
  have hi' : i < 244 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 28 ≤ n → n ≤ 271 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 28), ?_⟩
  have h := M_ok (n - 28) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 28 ≤ n → n + 28 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 28 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 28 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (28 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4512131619
