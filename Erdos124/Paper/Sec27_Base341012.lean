import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 4, 10, 12}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 4, 10, 12}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `305` entries for the `11` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·83 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base341012

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 4, 10, 12}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 83

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (10, 1), (12, 1),
   (4, 2), (3, 3), (4, 3), (3, 4), (10, 2),
   (12, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (10, 1), (12, 1),
   (4, 2), (3, 3), (4, 3), (3, 4), (10, 2),
   (12, 2), (3, 5), (4, 4), (3, 6), (10, 3),
   (4, 5), (12, 3), (3, 7), (4, 6), (3, 8),
   (10, 4), (4, 7), (3, 9), (12, 4), (3, 10),
   (4, 8), (10, 5), (3, 11), (12, 5), (4, 9),
   (3, 12), (10, 6), (4, 10), (3, 13), (12, 6),
   (4, 11), (3, 14), (10, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 387 + 83 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     140, 162, 148, 141, 142, 149, 150, 143, 192, 151, 155, 170,
     156, 167, 171, 157, 158, 196, 180, 159, 174, 181, 182, 175,
     199, 183, 187, 204, 188, 212, 205, 189, 190, 214, 207, 191,
     215, 219, 234, 220, 231, 235, 221, 222, 332, 244, 223, 238,
     245, 246, 239, 335, 247, 251, 347, 252, 348, 359, 253, 254,
     350, 567, 255, 351]
  , [     366, 373, 374, 367, 574, 375, 379, 388, 380, 603, 389, 381,
     382, 401, 391, 383, 1036, 396, 418, 404, 397, 398, 405, 406,
     399, 448, 407, 411, 426, 412, 423, 427, 413, 414, 452, 436,
     415, 430, 437, 438, 431, 455, 439, 443, 460, 444, 468, 461,
     445, 446, 470, 463, 447, 471, 475, 490, 476, 487, 491, 477,
     478, 695, 500, 479]
  , [     494, 501, 502, 495, 702, 503, 507, 703, 508, 731, 746, 509,
     510, 747, 733, 511, 844, 756, 735, 750, 757, 758, 751, 847,
     759, 763, 859, 764, 860, 871, 765, 766, 862, 1220, 767, 863,
     878, 885, 886, 879, 1223, 887, 891, 900, 892, 1236, 901, 893,
     894, 913, 903, 895, 1239, 908, 930, 916, 909, 910, 917, 918,
     911, 960, 919, 923]
  , [     938, 924, 935, 939, 925, 926, 964, 948, 927, 942, 949, 950,
     943, 967, 951, 955, 972, 956, 980, 973, 957, 958, 982, 975,
     959, 983, 987, 1002, 988, 999, 1003, 989, 990, 1420, 1012, 991,
     1006, 1013, 1014, 1007, 1423, 1015, 1019, 1435, 1020, 1436, 1447, 1021,
     1022, 1438, 1476, 1023, 1439, 1454, 1461, 1462, 1455, 1479, 1463, 1467,
     1484, 1468, 1492, 1485]
  , [     1469, 1470, 1494, 1487, 1471, 1495, 1499, 1514, 1500, 1511, 1515, 1501,
     1502, 1719, 1524, 1503, 1518, 1525, 1526, 1519, 1726, 1527, 1531, 1727,
     1532, 1755, 1770, 1533, 1534, 1771, 1757, 1535, 1868, 1780, 1759, 1774,
     1781, 1782, 1775, 1871, 1783, 1787, 1883, 1788, 1884, 1895, 1789, 1790,
     1886]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 305,
    maskSum lsU (getMask i) = i + 83 := by decide

theorem M_ok : ∀ i ∈ Finset.range 305,
    maskSum lsU (getMask i) = i + 83 := by
  intro i hi
  have hi' : i < 305 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 83 ≤ n → n ≤ 387 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 83), ?_⟩
  have h := M_ok (n - 83) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 83 ≤ n → n + 83 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 83 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 83 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (83 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

/-- A concrete instance: `D = {3, 4, 10, 12}`. -/
def D₁ : Finset ℕ := {3, 4, 10, 12}

theorem sigma_D₁ : ∑ d ∈ D₁, (d - 1 : ℚ)⁻¹ = 205 / 198 := by
  unfold D₁; norm_num

theorem B_D₁ : ∑ d ∈ D₁, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 997 / 198 := by
  unfold D₁; norm_num

theorem erdos124_D₁ : ∀ᶠ n in atTop, n ∈ ∑ d ∈ D₁, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_contains (D := D₁) (by decide) (by decide) ?_ ?_
  · rw [sigma_D₁]; norm_num
  · rw [B_D₁, sigma_D₁]; norm_num

end Erdos124.Paper.Base341012
