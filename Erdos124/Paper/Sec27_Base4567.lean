import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 6, 7}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 6, 7}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `248` entries for the `10` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·45 − 1`; no condition is imposed on the
extra rows of `D`.  The tuple `{3, 4, 5, 6, 7}` is recorded as a concrete instance.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4567

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 6, 7}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 45

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (6, 1), (7, 1), (4, 2),
   (5, 2), (6, 2), (7, 2), (4, 3), (5, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (6, 1), (7, 1), (4, 2),
   (5, 2), (6, 2), (7, 2), (4, 3), (5, 3),
   (6, 3), (4, 4), (7, 3), (5, 4), (4, 5),
   (6, 4), (7, 4), (5, 5), (4, 6), (6, 5),
   (5, 6), (4, 7), (7, 5), (6, 6), (4, 8),
   (5, 7), (7, 6), (4, 9), (6, 7), (5, 8),
   (7, 7), (4, 10), (6, 8), (5, 9), (4, 11),
   (7, 8), (5, 10), (6, 9)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 292 + 45 := by decide

def M0 : List ℕ :=
  [   49, 50, 47, 56, 76, 51, 53, 54, 58, 60,
   132, 55, 59, 61, 62, 134, 83, 85, 63, 90,
   92, 98, 87, 91, 93, 94, 101, 102, 106, 95,
   149, 103, 107, 109, 110, 151, 113, 114, 111, 120,
   166, 115, 117, 118, 122, 124, 173, 119, 123, 125,
   126, 175, 184, 204, 127, 181, 182, 186, 188, 295,
   183, 187, 189, 190]

theorem M0_ok : ∀ i ∈ Finset.range 64,
    maskSum lsU (lgetD M0 i) = i + 45 := by decide

def M1 : List ℕ :=
  [   305, 211, 213, 191, 218, 220, 226, 215, 219, 221,
   222, 229, 230, 234, 223, 390, 231, 235, 237, 238,
   348, 241, 242, 239, 248, 350, 243, 245, 246, 250,
   252, 359, 247, 251, 253, 254, 369, 370, 367, 255,
   422, 371, 373, 374, 378, 380, 429, 375, 379, 381,
   382, 431, 440, 460, 383, 437, 438, 442, 444, 558,
   439, 443, 445, 446]

theorem M1_ok : ∀ i ∈ Finset.range 64,
    maskSum lsU (lgetD M1 i) = i + 109 := by decide

def M2 : List ℕ :=
  [   568, 467, 469, 447, 474, 476, 482, 471, 475, 477,
   478, 485, 486, 490, 479, 575, 487, 491, 493, 494,
   603, 497, 498, 495, 504, 618, 499, 501, 502, 506,
   508, 622, 503, 507, 509, 510, 632, 678, 627, 511,
   630, 634, 636, 685, 631, 635, 637, 638, 687, 696,
   716, 639, 693, 694, 698, 700, 807, 695, 699, 701,
   702, 817, 723, 725]

theorem M2_ok : ∀ i ∈ Finset.range 64,
    maskSum lsU (lgetD M2 i) = i + 173 := by decide

def M3 : List ℕ :=
  [   703, 730, 732, 738, 727, 731, 733, 734, 741, 742,
   746, 735, 902, 743, 747, 749, 750, 860, 753, 754,
   751, 760, 862, 755, 757, 758, 762, 764, 871, 759,
   763, 765, 766, 881, 882, 879, 767, 934, 883, 885,
   886, 890, 892, 941, 887, 891, 893, 894, 943, 952,
   972, 895, 949, 950, 954, 956]

theorem M3_ok : ∀ i ∈ Finset.range 56,
    maskSum lsU (lgetD M3 i) = i + 237 := by decide

theorem tab : ∀ n, 45 ≤ n → n ≤ 292 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  by_cases h0 : n ≤ 108
  · refine ⟨lgetD M0 (n - 45), ?_⟩
    have h := M0_ok (n - 45) (Finset.mem_range.mpr (by omega))
    omega
  by_cases h1 : n ≤ 172
  · refine ⟨lgetD M1 (n - 109), ?_⟩
    have h := M1_ok (n - 109) (Finset.mem_range.mpr (by omega))
    omega
  by_cases h2 : n ≤ 236
  · refine ⟨lgetD M2 (n - 173), ?_⟩
    have h := M2_ok (n - 173) (Finset.mem_range.mpr (by omega))
    omega
  · refine ⟨lgetD M3 (n - 237), ?_⟩
    have h := M3_ok (n - 237) (Finset.mem_range.mpr (by omega))
    omega

theorem coverU : ∀ n, 45 ≤ n → n + 45 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 45 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 45 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (45 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

/-- A concrete instance: `D = {3, 4, 5, 6, 7}`. -/
def D₁ : Finset ℕ := {3, 4, 5, 6, 7}

theorem sigma_D₁ : ∑ d ∈ D₁, (d - 1 : ℚ)⁻¹ = 29 / 20 := by
  unfold D₁; norm_num

theorem B_D₁ : ∑ d ∈ D₁, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 129 / 20 := by
  unfold D₁; norm_num

theorem erdos124_D₁ : ∀ᶠ n in atTop, n ∈ ∑ d ∈ D₁, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_contains (D := D₁) (by decide) (by decide) ?_ ?_
  · rw [sigma_D₁]; norm_num
  · rw [B_D₁, sigma_D₁]; norm_num

end Erdos124.Paper.Base4567
