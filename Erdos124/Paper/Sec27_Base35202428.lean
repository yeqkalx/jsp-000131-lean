import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 20, 24, 28}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 20, 24, 28}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `129` entries for the `9` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·47 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base35202428

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 20, 24, 28}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 47

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (20, 1), (24, 1),
   (5, 2), (3, 3), (28, 1), (3, 4)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (20, 1), (24, 1),
   (5, 2), (3, 3), (28, 1), (3, 4), (5, 3),
   (3, 5), (20, 2), (24, 2), (5, 4), (3, 6),
   (28, 2), (3, 7), (5, 5), (3, 8), (20, 3),
   (24, 3), (5, 6), (3, 9), (28, 3), (3, 10),
   (5, 7), (20, 4), (3, 11), (24, 4), (5, 8),
   (3, 12), (28, 4), (3, 13), (5, 9), (20, 5),
   (3, 14), (24, 5), (5, 10), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 175 + 47 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     25, 41, 26, 42, 80, 27, 28, 44, 75, 29, 45, 30,
     46, 84, 31, 47, 54, 79, 86, 55, 166, 87, 56, 167,
     88, 57, 168, 58, 105, 90, 59, 60, 91, 92, 61, 172,
     62, 109, 94, 63, 174, 95, 111, 118, 182, 207, 119, 183,
     262, 120, 184, 263, 121, 185, 122, 186, 233, 123, 124, 188,
     219, 125, 189, 126]
  , [     190, 237, 127, 191, 270, 223, 239, 246, 278, 294, 247, 279,
     295, 248, 280, 296, 249, 281, 250, 282, 298, 251, 252, 284,
     300, 253, 285, 254, 286, 302, 255, 287, 303, 310, 335, 342,
     311, 422, 343, 312, 423, 344, 313, 424, 314, 361, 346, 315,
     316, 347, 348, 317, 428, 318, 365, 350, 319, 430, 351, 367,
     374, 438, 463, 375]
  , [     439]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 129,
    maskSum lsU (getMask i) = i + 47 := by decide

theorem M_ok : ∀ i ∈ Finset.range 129,
    maskSum lsU (getMask i) = i + 47 := by
  intro i hi
  have hi' : i < 129 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 47 ≤ n → n ≤ 175 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 47), ?_⟩
  have h := M_ok (n - 47) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 47 ≤ n → n + 47 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 47 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 47 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (47 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base35202428
