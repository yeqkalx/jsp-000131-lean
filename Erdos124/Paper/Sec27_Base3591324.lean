import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 9, 13, 24}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 9, 13, 24}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `201` entries for the `11` smallest labels of the row; the remaining
`32` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·101 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3591324

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 9, 13, 24}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 101

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (9, 1), (13, 1),
   (24, 1), (5, 2), (3, 3), (3, 4), (9, 2),
   (5, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (9, 1), (13, 1),
   (24, 1), (5, 2), (3, 3), (3, 4), (9, 2),
   (5, 3), (13, 2), (3, 5), (24, 2), (5, 4),
   (3, 6), (9, 3), (3, 7), (13, 3), (5, 5),
   (3, 8), (9, 4), (24, 3), (5, 6), (3, 9),
   (13, 4), (3, 10), (9, 5), (5, 7), (3, 11),
   (24, 4), (13, 5), (5, 8), (3, 12), (9, 6),
   (3, 13), (5, 9), (3, 14), (9, 7), (13, 6),
   (24, 5), (5, 10), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 301 + 101 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     245, 239, 246, 270, 288, 247, 252, 278, 321, 253, 279, 254,
     291, 292, 255, 387, 286, 304, 294, 287, 305, 295, 300, 332,
     391, 301, 308, 302, 334, 309, 303, 310, 342, 399, 311, 316,
     348, 355, 317, 349, 318, 350, 368, 319, 351, 369, 359, 364,
     423, 428, 365, 372, 366, 436, 373, 367, 374, 431, 438, 375,
     380, 439, 444, 381]
  , [     483, 382, 477, 446, 383, 496, 447, 479, 497, 487, 492, 774,
     1110, 493, 500, 494, 1116, 501, 495, 502, 782, 800, 503, 508,
     790, 833, 509, 791, 510, 803, 804, 511, 899, 798, 816, 806,
     799, 817, 807, 812, 844, 903, 813, 820, 814, 846, 821, 815,
     822, 854, 911, 823, 828, 860, 867, 829, 861, 830, 862, 880,
     831, 863, 881, 871]
  , [     876, 935, 940, 877, 884, 878, 948, 885, 879, 886, 943, 950,
     887, 892, 951, 956, 893, 995, 894, 989, 958, 895, 1008, 959,
     991, 1009, 999, 1004, 1334, 1366, 1005, 1012, 1006, 1372, 1013, 1007,
     1014, 1342, 1374, 1015, 1020, 1375, 1393, 1021, 1388, 1022, 1452, 1389,
     1023, 1390, 1460, 1397, 1391, 1398, 1455, 1462, 1399, 1404, 1463, 1468,
     1405, 1507, 1406, 1501]
  , [     1470, 1407, 1520, 1471, 1503, 1521, 1511, 1516, 1798]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 201,
    maskSum lsU (getMask i) = i + 101 := by decide

theorem M_ok : ∀ i ∈ Finset.range 201,
    maskSum lsU (getMask i) = i + 101 := by
  intro i hi
  have hi' : i < 201 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 101 ≤ n → n ≤ 301 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 101), ?_⟩
  have h := M_ok (n - 101) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 101 ≤ n → n + 101 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 101 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 101 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (101 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

/-- A concrete instance: `D = {3, 5, 9, 13, 24}`. -/
def D₁ : Finset ℕ := {3, 5, 9, 13, 24}

theorem sigma_D₁ : ∑ d ∈ D₁, (d - 1 : ℚ)⁻¹ = 553 / 552 := by
  unfold D₁; norm_num

theorem B_D₁ : ∑ d ∈ D₁, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 3313 / 552 := by
  unfold D₁; norm_num

theorem erdos124_D₁ : ∀ᶠ n in atTop, n ∈ ∑ d ∈ D₁, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_contains (D := D₁) (by decide) (by decide) ?_ ?_
  · rw [sigma_D₁]; norm_num
  · rw [B_D₁, sigma_D₁]; norm_num

end Erdos124.Paper.Base3591324
