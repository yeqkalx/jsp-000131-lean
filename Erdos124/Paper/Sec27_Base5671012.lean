import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {5, 6, 7, 10, 12}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {5, 6, 7, 10, 12}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `224` entries for the `10` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·76 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base5671012

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {5, 6, 7, 10, 12}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 76

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (5, 1), (6, 1), (7, 1), (10, 1), (12, 1),
   (5, 2), (6, 2), (7, 2), (10, 2), (5, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (5, 1), (6, 1), (7, 1), (10, 1), (12, 1),
   (5, 2), (6, 2), (7, 2), (10, 2), (5, 3),
   (12, 2), (6, 3), (7, 3), (5, 4), (10, 3),
   (6, 4), (12, 3), (7, 4), (5, 5), (6, 5),
   (10, 4), (5, 6), (7, 5), (12, 4), (6, 6),
   (5, 7), (10, 5), (7, 6), (12, 5), (6, 7),
   (5, 8), (7, 7), (10, 6), (6, 8), (5, 9),
   (12, 6), (7, 8), (5, 10), (10, 7), (6, 9)]

theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide

theorem D₀_nonempty : D₀.Nonempty := by decide

theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ 11 := by decide

theorem bound_Y : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < Y → p.2 < 11 := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ 11 ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)
  have := pow_ge p.1 h1
  unfold labelWeight at h3
  omega

theorem labelsBelow_Y : labelsBelow D₀ 1 Y =
    (D₀ ×ˢ Finset.range 11).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < Y) :=
  labelsBelow_eq_of_range bound_Y (by decide)

theorem labelsBelow_eq : labelsBelow D₀ 1 Y = lsAll.toFinset := by
  rw [labelsBelow_Y]; decide

theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ 1 Y := by
  rw [labelsBelow_eq]; decide

theorem lsU_nodup : lsU.Nodup := by decide

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 299 + 76 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     95, 106, 108, 103, 116, 164, 107, 109, 110, 117, 118, 166,
     121, 111, 124, 119, 167, 180, 123, 125, 126, 174, 181, 182,
     201, 127, 175, 188, 183, 257, 203, 187, 189, 190, 214, 259,
     217, 207, 191, 215, 226, 228, 219, 221, 222, 227, 229, 230,
     277, 223, 234, 236, 231, 244, 279, 235, 237, 238, 245, 246,
     291, 249, 239, 252]
  , [     247, 298, 300, 251, 253, 254, 299, 301, 302, 309, 255, 329,
     313, 303, 316, 311, 388, 331, 315, 317, 318, 342, 390, 345,
     335, 319, 343, 354, 356, 347, 349, 350, 355, 357, 358, 566,
     351, 362, 364, 359, 372, 420, 363, 365, 366, 373, 374, 422,
     377, 367, 380, 375, 423, 436, 379, 381, 382, 430, 437, 438,
     457, 383, 431, 444]
  , [     439, 628, 459, 443, 445, 446, 470, 630, 473, 463, 447, 471,
     482, 484, 475, 477, 478, 483, 485, 486, 694, 479, 490, 492,
     487, 500, 769, 491, 493, 494, 501, 502, 771, 505, 495, 508,
     503, 738, 740, 507, 509, 510, 739, 741, 742, 789, 511, 746,
     748, 743, 756, 791, 747, 749, 750, 757, 758, 803, 761, 751,
     764, 759, 810, 812]
  , [     763, 765, 766, 811, 813, 814, 821, 767, 841, 825, 815, 828,
     823, 900, 843, 827, 829, 830, 854, 902, 857, 847, 831, 855,
     866, 868, 859, 861, 862, 867, 869, 870]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 224,
    maskSum lsU (getMask i) = i + 76 := by decide

theorem M_ok : ∀ i ∈ Finset.range 224,
    maskSum lsU (getMask i) = i + 76 := by
  intro i hi
  have hi' : i < 224 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 76 ≤ n → n ≤ 299 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 76), ?_⟩
  have h := M_ok (n - 76) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 76 ≤ n → n + 76 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 76 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 76 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (76 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base5671012
