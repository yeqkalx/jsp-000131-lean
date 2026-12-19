import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 8, 12, 14, 17, 24}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 8, 12, 14, 17, 24}` and the cutoff `k = 1` at the cap `Y = 268435456`.  The seed certificate is a
mask table with `168` entries for the `9` smallest labels of the row; the remaining
`39` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·28 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4812141724

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 8, 12, 14, 17, 24}

/-- The cap. -/
def Y : ℕ := 268435456

/-- The edge of the seed interval. -/
def E : ℕ := 28

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (8, 1), (12, 1), (14, 1), (4, 2),
   (17, 1), (24, 1), (4, 3), (8, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (8, 1), (12, 1), (14, 1), (4, 2),
   (17, 1), (24, 1), (4, 3), (8, 2), (12, 2),
   (14, 2), (4, 4), (17, 2), (8, 3), (24, 2),
   (4, 5), (12, 3), (14, 3), (4, 6), (8, 4),
   (17, 3), (24, 3), (4, 7), (12, 4), (8, 5),
   (14, 4), (4, 8), (17, 4), (12, 5), (4, 9),
   (8, 6), (24, 4), (14, 5), (4, 10), (17, 5),
   (8, 7), (12, 6), (4, 11), (14, 6), (24, 5),
   (4, 12), (8, 8), (17, 6), (12, 7), (4, 13),
   (14, 7), (8, 9), (24, 6)]

theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide

theorem D₀_nonempty : D₀.Nonempty := by decide

theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ 14 := by decide

theorem bound_Y : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < Y → p.2 < 14 := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ 14 ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)
  have := pow_ge p.1 h1
  unfold labelWeight at h3
  omega

theorem labelsBelow_Y : labelsBelow D₀ 1 Y =
    (D₀ ×ˢ Finset.range 14).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < Y) :=
  labelsBelow_eq_of_range bound_Y (by decide)

theorem labelsBelow_eq : labelsBelow D₀ 1 Y = lsAll.toFinset := by
  rw [labelsBelow_Y]; decide

theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ 1 Y := by
  rw [labelsBelow_eq]; decide

theorem lsU_nodup : lsU.Nodup := by decide

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 195 + 28 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     19, 35, 13, 40, 21, 37, 14, 41, 22, 38, 15, 42,
     23, 39, 27, 43, 70, 51, 29, 45, 71, 53, 30, 46,
     83, 54, 31, 47, 85, 55, 78, 59, 86, 102, 79, 61,
     87, 103, 91, 62, 129, 115, 93, 63, 130, 117, 94, 110,
     131, 118, 95, 111, 133, 119, 137, 123, 134, 161, 138, 125,
     135, 162, 139, 126]
  , [     147, 163, 141, 127, 149, 165, 142, 169, 150, 166, 143, 170,
     151, 167, 155, 171, 198, 179, 157, 173, 199, 181, 158, 174,
     211, 182, 159, 175, 213, 183, 206, 187, 214, 230, 207, 189,
     215, 231, 219, 190, 385, 243, 221, 191, 386, 245, 222, 238,
     387, 246, 223, 239, 389, 247, 393, 251, 390, 417, 394, 253,
     391, 418, 395, 254]
  , [     403, 419, 397, 255, 405, 421, 398, 425, 406, 422, 399, 426,
     407, 423, 411, 427, 454, 435, 413, 429, 455, 437, 414, 430,
     467, 438, 415, 431, 469, 439, 462, 443, 470, 486, 463, 445,
     471, 487, 475, 446]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 168,
    maskSum lsU (getMask i) = i + 28 := by decide

theorem M_ok : ∀ i ∈ Finset.range 168,
    maskSum lsU (getMask i) = i + 28 := by
  intro i hi
  have hi' : i < 168 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 28 ≤ n → n ≤ 195 → ∃ m, maskSum lsU m = n := by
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
      (268435456 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4812141724
