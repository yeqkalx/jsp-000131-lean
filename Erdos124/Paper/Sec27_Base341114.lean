import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 4, 11, 14}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 4, 11, 14}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `259` entries for the `11` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·144 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base341114

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 4, 11, 14}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 144

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (11, 1), (14, 1),
   (4, 2), (3, 3), (4, 3), (3, 4), (11, 2),
   (14, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (11, 1), (14, 1),
   (4, 2), (3, 3), (4, 3), (3, 4), (11, 2),
   (14, 2), (3, 5), (4, 4), (3, 6), (4, 5),
   (11, 3), (3, 7), (14, 3), (4, 6), (3, 8),
   (11, 4), (4, 7), (3, 9), (14, 4), (3, 10),
   (4, 8), (11, 5), (3, 11), (4, 9), (3, 12),
   (14, 5), (4, 10), (3, 13), (11, 6), (4, 11),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 402 + 144 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     253, 254, 350, 365, 255, 351, 373, 367, 377, 378, 375, 540,
     379, 389, 380, 393, 394, 381, 382, 395, 417, 383, 403, 567,
     397, 398, 408, 405, 399, 409, 410, 407, 426, 411, 433, 412,
     603, 428, 413, 414, 429, 430, 415, 437, 431, 441, 442, 439,
     460, 443, 631, 444, 462, 472, 445, 446, 473, 474, 447, 490,
     475, 497, 476, 1032]
  , [     492, 477, 478, 493, 494, 479, 501, 495, 505, 506, 503, 668,
     507, 684, 508, 670, 685, 509, 510, 693, 687, 511, 698, 695,
     716, 699, 795, 700, 718, 728, 701, 702, 729, 730, 703, 746,
     731, 753, 732, 826, 748, 733, 734, 749, 750, 735, 757, 751,
     761, 762, 759, 831, 763, 859, 764, 860, 1119, 765, 766, 862,
     877, 767, 863, 885]
  , [     879, 889, 890, 887, 1149, 891, 901, 892, 905, 906, 893, 894,
     907, 929, 895, 915, 1177, 909, 910, 920, 917, 911, 921, 922,
     919, 938, 923, 945, 924, 1183, 940, 925, 926, 941, 942, 927,
     949, 943, 953, 954, 951, 972, 955, 1241, 956, 974, 984, 957,
     958, 985, 986, 959, 1002, 987, 1009, 988, 1247, 1004, 989, 990,
     1005, 1006, 991, 1013]
  , [     1007, 1017, 1018, 1015, 1277, 1019, 1374, 1020, 1279, 1375, 1021, 1022,
     1401, 1402, 1023, 1564, 1403, 1413, 1404, 1417, 1418, 1405, 1406, 1419,
     1441, 1407, 1427, 1591, 1421, 1422, 1432, 1429, 1423, 1433, 1434, 1431,
     1450, 1435, 1457, 1436, 1627, 1452, 1437, 1438, 1453, 1454, 1439, 1461,
     1455, 1465, 1466, 1463, 1484, 1467, 1655, 1468, 1486, 1496, 1469, 1470,
     1497, 1498, 1471, 1514]
  , [     1499, 1521, 1500]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 259,
    maskSum lsU (getMask i) = i + 144 := by decide

theorem M_ok : ∀ i ∈ Finset.range 259,
    maskSum lsU (getMask i) = i + 144 := by
  intro i hi
  have hi' : i < 259 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 144 ≤ n → n ≤ 402 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 144), ?_⟩
  have h := M_ok (n - 144) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 144 ≤ n → n + 144 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 144 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 144 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (144 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

/-- A concrete instance: `D = {3, 4, 11, 14}`. -/
def D₁ : Finset ℕ := {3, 4, 11, 14}

theorem sigma_D₁ : ∑ d ∈ D₁, (d - 1 : ℚ)⁻¹ = 197 / 195 := by
  unfold D₁; norm_num

theorem B_D₁ : ∑ d ∈ D₁, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 977 / 195 := by
  unfold D₁; norm_num

theorem erdos124_D₁ : ∀ᶠ n in atTop, n ∈ ∑ d ∈ D₁, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_contains (D := D₁) (by decide) (by decide) ?_ ?_
  · rw [sigma_D₁]; norm_num
  · rw [B_D₁, sigma_D₁]; norm_num

end Erdos124.Paper.Base341114
