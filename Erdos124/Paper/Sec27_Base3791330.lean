import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 13, 30}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 13, 30}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `182` entries for the `10` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·64 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791330

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 13, 30}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 64

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (13, 1),
   (3, 3), (30, 1), (7, 2), (3, 4), (9, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (13, 1),
   (3, 3), (30, 1), (7, 2), (3, 4), (9, 2),
   (13, 2), (3, 5), (7, 3), (3, 6), (9, 3),
   (30, 2), (3, 7), (13, 3), (7, 4), (3, 8),
   (9, 4), (7, 5), (3, 9), (30, 3), (13, 4),
   (3, 10), (9, 5), (7, 6), (3, 11), (13, 5),
   (3, 12), (9, 6), (30, 4), (7, 7), (3, 13),
   (3, 14), (9, 7), (13, 6), (7, 8), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 245 + 64 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     93, 62, 100, 99, 63, 101, 112, 95, 147, 102, 142, 108,
     103, 114, 109, 116, 115, 151, 110, 157, 257, 111, 118, 158,
     124, 119, 159, 125, 166, 261, 172, 126, 178, 173, 127, 179,
     205, 174, 211, 276, 175, 182, 224, 188, 183, 225, 189, 215,
     284, 221, 190, 228, 227, 191, 229, 240, 223, 304, 230, 325,
     236, 231, 242, 237]
  , [     244, 243, 308, 238, 333, 302, 239, 246, 303, 252, 247, 316,
     253, 353, 317, 343, 254, 349, 318, 255, 355, 319, 357, 368,
     351, 403, 358, 398, 364, 359, 370, 365, 372, 371, 407, 366,
     413, 769, 367, 374, 414, 380, 375, 415, 381, 422, 773, 428,
     382, 434, 429, 383, 435, 461, 430, 467, 788, 431, 438, 480,
     444, 439, 481, 445]
  , [     471, 796, 477, 446, 484, 483, 447, 485, 496, 479, 816, 486,
     837, 492, 487, 498, 493, 500, 499, 820, 494, 845, 814, 495,
     502, 815, 508, 503, 828, 509, 865, 829, 855, 510, 861, 830,
     511, 867, 831, 869, 880, 863, 915, 870, 910, 876, 871, 882,
     877, 884, 883, 919, 878, 925]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 182,
    maskSum lsU (getMask i) = i + 64 := by decide

theorem M_ok : ∀ i ∈ Finset.range 182,
    maskSum lsU (getMask i) = i + 64 := by
  intro i hi
  have hi' : i < 182 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 64 ≤ n → n ≤ 245 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base3791330
