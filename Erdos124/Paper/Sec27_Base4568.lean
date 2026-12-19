import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 6, 8}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 6, 8}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `163` entries for the `9` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·33 − 1`; no condition is imposed on the
extra rows of `D`.  The tuple `{3, 4, 5, 6, 8}` is recorded as a concrete instance.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4568

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 6, 8}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 33

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (6, 1), (8, 1), (4, 2),
   (5, 2), (6, 2), (4, 3), (8, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (6, 1), (8, 1), (4, 2),
   (5, 2), (6, 2), (4, 3), (8, 2), (5, 3),
   (6, 3), (4, 4), (8, 3), (5, 4), (4, 5),
   (6, 4), (5, 5), (4, 6), (8, 4), (6, 5),
   (5, 6), (4, 7), (8, 5), (6, 6), (4, 8),
   (5, 7), (4, 9), (8, 6), (6, 7), (5, 8),
   (4, 10), (6, 8), (5, 9), (8, 7), (4, 11),
   (5, 10), (6, 9)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 195 + 33 := by decide

def M0 : List ℕ :=
  [   27, 29, 30, 38, 41, 42, 31, 39, 48, 43,
   45, 46, 49, 50, 52, 47, 56, 51, 53, 54,
   57, 58, 60, 55, 82, 59, 61, 62, 83, 85,
   86, 63, 90, 92, 87, 129, 91, 93, 94, 102,
   105, 106, 95, 103, 112, 107, 109, 110, 113, 114,
   116, 111, 120, 115, 117, 118, 121, 122, 124, 119,
   154, 123, 125, 126]

theorem M0_ok : ∀ i ∈ Finset.range 64,
    maskSum lsU (lgetD M0 i) = i + 33 := by decide

def M1 : List ℕ :=
  [   155, 157, 158, 127, 169, 170, 159, 167, 176, 171,
   173, 174, 177, 178, 180, 175, 184, 179, 181, 182,
   185, 186, 188, 183, 210, 187, 189, 190, 211, 213,
   214, 191, 218, 220, 215, 385, 219, 221, 222, 230,
   233, 234, 223, 231, 240, 235, 237, 238, 241, 242,
   244, 239, 248, 243, 245, 246, 249, 250, 252, 247,
   410, 251, 253, 254]

theorem M1_ok : ∀ i ∈ Finset.range 64,
    maskSum lsU (lgetD M1 i) = i + 97 := by decide

def M2 : List ℕ :=
  [   411, 413, 414, 255, 425, 426, 415, 423, 432, 427,
   429, 430, 433, 434, 436, 431, 440, 435, 437, 438,
   441, 442, 444, 439, 466, 443, 445, 446, 467, 469,
   470, 447, 474, 476, 471]

theorem M2_ok : ∀ i ∈ Finset.range 35,
    maskSum lsU (lgetD M2 i) = i + 161 := by decide

theorem tab : ∀ n, 33 ≤ n → n ≤ 195 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  by_cases h0 : n ≤ 96
  · refine ⟨lgetD M0 (n - 33), ?_⟩
    have h := M0_ok (n - 33) (Finset.mem_range.mpr (by omega))
    omega
  by_cases h1 : n ≤ 160
  · refine ⟨lgetD M1 (n - 97), ?_⟩
    have h := M1_ok (n - 97) (Finset.mem_range.mpr (by omega))
    omega
  · refine ⟨lgetD M2 (n - 161), ?_⟩
    have h := M2_ok (n - 161) (Finset.mem_range.mpr (by omega))
    omega

theorem coverU : ∀ n, 33 ≤ n → n + 33 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 33 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 33 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (33 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

/-- A concrete instance: `D = {3, 4, 5, 6, 8}`. -/
def D₁ : Finset ℕ := {3, 4, 5, 6, 8}

theorem sigma_D₁ : ∑ d ∈ D₁, (d - 1 : ℚ)⁻¹ = 599 / 420 := by
  unfold D₁; norm_num

theorem B_D₁ : ∑ d ∈ D₁, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 2699 / 420 := by
  unfold D₁; norm_num

theorem erdos124_D₁ : ∀ᶠ n in atTop, n ∈ ∑ d ∈ D₁, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_contains (D := D₁) (by decide) (by decide) ?_ ?_
  · rw [sigma_D₁]; norm_num
  · rw [B_D₁, sigma_D₁]; norm_num

end Erdos124.Paper.Base4568
