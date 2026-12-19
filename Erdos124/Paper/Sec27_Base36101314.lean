import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 10, 13, 14}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 10, 13, 14}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `130` entries for the `9` smallest labels of the row; the remaining
`34` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·35 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base36101314

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 10, 13, 14}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 35

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (10, 1), (13, 1),
   (14, 1), (3, 3), (6, 2), (3, 4)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (10, 1), (13, 1),
   (14, 1), (3, 3), (6, 2), (3, 4), (10, 2),
   (13, 2), (14, 2), (6, 3), (3, 5), (3, 6),
   (10, 3), (6, 4), (3, 7), (13, 3), (14, 3),
   (3, 8), (6, 5), (10, 4), (3, 9), (13, 4),
   (14, 4), (6, 6), (3, 10), (10, 5), (3, 11),
   (6, 7), (13, 5), (3, 12), (14, 5), (10, 6),
   (3, 13), (6, 8), (3, 14), (13, 6), (14, 6),
   (10, 7), (6, 9), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 164 + 35 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     29, 45, 56, 30, 46, 57, 31, 47, 58, 97, 55, 59,
     98, 133, 61, 88, 104, 62, 89, 105, 63, 90, 106, 87,
     91, 107, 142, 93, 109, 120, 94, 110, 121, 95, 111, 122,
     157, 119, 123, 158, 174, 125, 159, 175, 126, 225, 183, 127,
     226, 257, 189, 216, 232, 190, 217, 233, 191, 218, 234, 215,
     219, 235, 266, 221]
  , [     237, 248, 222, 238, 249, 223, 239, 250, 281, 247, 251, 282,
     298, 253, 283, 299, 254, 285, 301, 255, 286, 302, 313, 287,
     303, 314, 353, 311, 315, 354, 389, 317, 344, 360, 318, 345,
     361, 319, 346, 362, 343, 347, 363, 398, 349, 365, 376, 350,
     366, 377, 351, 367, 378, 413, 375, 379, 414, 430, 381, 415,
     431, 382, 481, 439]
  , [     383, 482]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 130,
    maskSum lsU (getMask i) = i + 35 := by decide

theorem M_ok : ∀ i ∈ Finset.range 130,
    maskSum lsU (getMask i) = i + 35 := by
  intro i hi
  have hi' : i < 130 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 35 ≤ n → n ≤ 164 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 35), ?_⟩
  have h := M_ok (n - 35) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 35 ≤ n → n + 35 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 35 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 35 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (35 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base36101314
