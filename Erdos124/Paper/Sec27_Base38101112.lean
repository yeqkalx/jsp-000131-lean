import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 10, 11, 12}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 10, 11, 12}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `111` entries for the `8` smallest labels of the row; the remaining
`33` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·17 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38101112

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 10, 11, 12}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 17

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (10, 1), (11, 1),
   (12, 1), (3, 3), (8, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (10, 1), (11, 1),
   (12, 1), (3, 3), (8, 2), (3, 4), (10, 2),
   (11, 2), (12, 2), (3, 5), (8, 3), (3, 6),
   (10, 3), (11, 3), (12, 3), (3, 7), (8, 4),
   (3, 8), (10, 4), (11, 4), (3, 9), (12, 4),
   (8, 5), (3, 10), (10, 5), (11, 5), (3, 11),
   (12, 5), (8, 6), (3, 12), (10, 6), (3, 13),
   (11, 6), (8, 7), (12, 6), (3, 14), (10, 7),
   (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 127 + 17 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     6, 10, 12, 7, 11, 13, 21, 25, 41, 49, 14, 22,
     26, 15, 23, 27, 29, 45, 53, 57, 72, 30, 46, 54,
     31, 47, 55, 59, 61, 76, 71, 75, 77, 62, 89, 105,
     63, 78, 86, 90, 79, 87, 91, 93, 109, 117, 121, 128,
     94, 110, 118, 95, 111, 119, 123, 125, 132, 136, 131, 133,
     126, 145, 161, 127]
  , [     134, 138, 140, 135, 139, 141, 149, 153, 169, 177, 142, 150,
     154, 143, 151, 155, 157, 173, 181, 185, 200, 158, 174, 182,
     159, 175, 183, 187, 189, 204, 199, 203, 205, 190, 217, 233,
     191, 206, 214, 218, 207, 215, 219, 221, 237, 245, 249]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 111,
    maskSum lsU (getMask i) = i + 17 := by decide

theorem M_ok : ∀ i ∈ Finset.range 111,
    maskSum lsU (getMask i) = i + 17 := by
  intro i hi
  have hi' : i < 111 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 17 ≤ n → n ≤ 127 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 17), ?_⟩
  have h := M_ok (n - 17) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 17 ≤ n → n + 17 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 17 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 17 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (17 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base38101112
