import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 10, 19, 21}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 10, 19, 21}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `159` entries for the `9` smallest labels of the row; the remaining
`32` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·27 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base36101921

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 10, 19, 21}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 27

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (10, 1), (19, 1),
   (21, 1), (3, 3), (6, 2), (3, 4)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (10, 1), (19, 1),
   (21, 1), (3, 3), (6, 2), (3, 4), (10, 2),
   (6, 3), (3, 5), (19, 2), (21, 2), (3, 6),
   (10, 3), (6, 4), (3, 7), (3, 8), (19, 3),
   (6, 5), (21, 3), (10, 4), (3, 9), (6, 6),
   (3, 10), (10, 5), (19, 4), (3, 11), (21, 4),
   (6, 7), (3, 12), (10, 6), (3, 13), (6, 8),
   (19, 5), (21, 5), (3, 14), (10, 7), (6, 9),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 185 + 27 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     34, 15, 24, 35, 21, 25, 37, 22, 26, 38, 23, 27,
     39, 43, 29, 70, 45, 30, 71, 46, 31, 96, 47, 56,
     97, 53, 57, 98, 54, 58, 99, 55, 59, 101, 86, 61,
     102, 87, 62, 103, 107, 63, 165, 109, 94, 166, 110, 95,
     167, 111, 120, 198, 117, 121, 199, 118, 122, 224, 119, 123,
     225, 181, 125, 226]
  , [     182, 126, 227, 183, 127, 229, 214, 189, 230, 215, 190, 231,
     235, 191, 289, 237, 222, 290, 238, 223, 291, 239, 248, 293,
     245, 249, 294, 246, 250, 295, 247, 251, 326, 301, 253, 327,
     302, 254, 352, 303, 255, 353, 309, 313, 354, 310, 314, 355,
     311, 315, 357, 342, 317, 358, 343, 318, 359, 363, 319, 421,
     365, 350, 422, 366]
  , [     351, 423, 367, 376, 454, 373, 377, 455, 374, 378, 480, 375,
     379, 481, 437, 381, 482, 438, 382, 483, 439, 383, 485, 470,
     445, 486, 471, 446, 487, 491, 447]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 159,
    maskSum lsU (getMask i) = i + 27 := by decide

theorem M_ok : ∀ i ∈ Finset.range 159,
    maskSum lsU (getMask i) = i + 27 := by
  intro i hi
  have hi' : i < 159 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 27 ≤ n → n ≤ 185 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 27), ?_⟩
  have h := M_ok (n - 27) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 27 ≤ n → n + 27 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 27 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 27 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (27 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base36101921
