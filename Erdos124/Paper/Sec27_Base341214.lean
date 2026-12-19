import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 4, 12, 14}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 4, 12, 14}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `259` entries for the `11` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·156 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base341214

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 4, 12, 14}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 156

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (12, 1), (14, 1),
   (4, 2), (3, 3), (4, 3), (3, 4), (12, 2),
   (14, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (12, 1), (14, 1),
   (4, 2), (3, 3), (4, 3), (3, 4), (12, 2),
   (14, 2), (3, 5), (4, 4), (3, 6), (4, 5),
   (12, 3), (3, 7), (14, 3), (4, 6), (3, 8),
   (4, 7), (3, 9), (12, 4), (14, 4), (3, 10),
   (4, 8), (3, 11), (12, 5), (4, 9), (3, 12),
   (14, 5), (4, 10), (3, 13), (12, 6), (4, 11),
   (3, 14), (14, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 414 + 156 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     517, 379, 390, 380, 393, 391, 381, 382, 395, 418, 383, 532,
     404, 397, 398, 405, 406, 399, 409, 407, 425, 423, 411, 434,
     412, 452, 428, 413, 414, 429, 430, 415, 438, 431, 441, 439,
     482, 460, 443, 468, 444, 462, 469, 445, 446, 473, 471, 447,
     487, 475, 498, 476, 620, 492, 477, 478, 493, 494, 479, 502,
     495, 505, 503, 1044]
  , [     635, 507, 636, 508, 647, 637, 509, 510, 674, 639, 511, 660,
     653, 654, 661, 662, 655, 665, 663, 681, 679, 667, 690, 668,
     708, 684, 669, 670, 685, 686, 671, 694, 687, 697, 695, 738,
     716, 699, 724, 700, 718, 725, 701, 702, 729, 727, 703, 743,
     731, 754, 732, 823, 748, 733, 734, 749, 750, 735, 758, 751,
     761, 759, 855, 831]
  , [     763, 859, 764, 860, 1167, 765, 766, 862, 877, 767, 863, 886,
     879, 889, 887, 1182, 1197, 891, 902, 892, 905, 903, 893, 894,
     907, 930, 895, 1212, 916, 909, 910, 917, 918, 911, 921, 919,
     937, 935, 923, 946, 924, 964, 940, 925, 926, 941, 942, 927,
     950, 943, 953, 951, 994, 972, 955, 980, 956, 974, 981, 957,
     958, 985, 983, 959]
  , [     999, 987, 1010, 988, 1541, 1004, 989, 990, 1005, 1006, 991, 1014,
     1007, 1017, 1015, 1556, 1428, 1019, 1422, 1020, 1430, 1423, 1021, 1022,
     1449, 1447, 1023, 1458, 1436, 1476, 1452, 1437, 1438, 1453, 1454, 1439,
     1462, 1455, 1465, 1463, 1506, 1484, 1467, 1492, 1468, 1486, 1493, 1469,
     1470, 1497, 1495, 1471, 1511, 1499, 1522, 1500, 1644, 1516, 1501, 1502,
     1517, 1518, 1503, 1526]
  , [     1519, 1529, 1527]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 259,
    maskSum lsU (getMask i) = i + 156 := by decide

theorem M_ok : ∀ i ∈ Finset.range 259,
    maskSum lsU (getMask i) = i + 156 := by
  intro i hi
  have hi' : i < 259 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 156 ≤ n → n ≤ 414 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 156), ?_⟩
  have h := M_ok (n - 156) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 156 ≤ n → n + 156 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 156 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 156 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (156 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

/-- A concrete instance: `D = {3, 4, 12, 14}`. -/
def D₁ : Finset ℕ := {3, 4, 12, 14}

theorem sigma_D₁ : ∑ d ∈ D₁, (d - 1 : ℚ)⁻¹ = 859 / 858 := by
  unfold D₁; norm_num

theorem B_D₁ : ∑ d ∈ D₁, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 4291 / 858 := by
  unfold D₁; norm_num

theorem erdos124_D₁ : ∀ᶠ n in atTop, n ∈ ∑ d ∈ D₁, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_contains (D := D₁) (by decide) (by decide) ?_ ?_
  · rw [sigma_D₁]; norm_num
  · rw [B_D₁, sigma_D₁]; norm_num

end Erdos124.Paper.Base341214
