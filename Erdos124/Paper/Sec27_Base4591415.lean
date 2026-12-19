import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 9, 14, 15}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 9, 14, 15}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `229` entries for the `11` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·163 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4591415

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 9, 14, 15}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 163

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (9, 1), (14, 1), (15, 1),
   (4, 2), (5, 2), (4, 3), (9, 2), (5, 3),
   (14, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (9, 1), (14, 1), (15, 1),
   (4, 2), (5, 2), (4, 3), (9, 2), (5, 3),
   (14, 2), (15, 2), (4, 4), (5, 4), (9, 3),
   (4, 5), (14, 3), (5, 5), (15, 3), (4, 6),
   (9, 4), (5, 6), (4, 7), (14, 4), (15, 4),
   (9, 5), (4, 8), (5, 7), (4, 9), (5, 8),
   (9, 6), (14, 5), (15, 5), (4, 10), (5, 9),
   (4, 11), (9, 7), (14, 6), (5, 10), (15, 6)]

theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide

theorem D₀_nonempty : D₀.Nonempty := by decide

theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ 12 := by decide

theorem bound_Y : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < Y → p.2 < 12 := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ 12 ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)
  have := pow_ge p.1 h1
  unfold labelWeight at h3
  omega

theorem labelsBelow_Y : labelsBelow D₀ 1 Y =
    (D₀ ×ˢ Finset.range 12).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < Y) :=
  labelsBelow_eq_of_range bound_Y (by decide)

theorem labelsBelow_eq : labelsBelow D₀ 1 Y = lsAll.toFinset := by
  rw [labelsBelow_Y]; decide

theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ 1 Y := by
  rw [labelsBelow_eq]; decide

theorem lsU_nodup : lsU.Nodup := by decide

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 391 + 163 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     391, 381, 382, 418, 541, 395, 383, 419, 610, 397, 398, 406,
     422, 432, 399, 407, 410, 426, 434, 591, 411, 427, 435, 480,
     413, 414, 430, 438, 482, 415, 431, 439, 442, 1024, 461, 462,
     443, 486, 496, 463, 445, 446, 490, 498, 647, 447, 491, 499,
     770, 477, 478, 494, 502, 653, 479, 495, 503, 506, 655, 663,
     666, 507, 690, 786]
  , [     667, 509, 510, 736, 669, 670, 511, 694, 738, 671, 687, 695,
     698, 794, 717, 718, 699, 742, 752, 719, 701, 702, 746, 754,
     822, 703, 747, 755, 823, 733, 734, 750, 758, 827, 735, 751,
     759, 762, 830, 874, 882, 763, 831, 875, 883, 765, 766, 862,
     878, 886, 767, 863, 879, 887, 890, 1282, 901, 902, 891, 928,
     1165, 903, 893, 894]
  , [     930, 1167, 907, 895, 931, 1202, 909, 910, 918, 934, 944, 911,
     919, 922, 938, 946, 1183, 923, 939, 947, 992, 925, 926, 942,
     950, 994, 927, 943, 951, 954, 1266, 973, 974, 955, 998, 1008,
     975, 957, 958, 1002, 1010, 1247, 959, 1003, 1011, 1342, 989, 990,
     1006, 1014, 1387, 991, 1007, 1015, 1018, 1390, 1398, 1279, 1019, 1391,
     1399, 1402, 1021, 1022]
  , [     1414, 1403, 1440, 1023, 1415, 1405, 1406, 1442, 1565, 1419, 1407, 1443,
     1634, 1421, 1422, 1430, 1446, 1456, 1423, 1431, 1434, 1450, 1458, 1615,
     1435, 1451, 1459, 1504, 1437, 1438, 1454, 1462, 1506, 1439, 1455, 1463,
     1466]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 229,
    maskSum lsU (getMask i) = i + 163 := by decide

theorem M_ok : ∀ i ∈ Finset.range 229,
    maskSum lsU (getMask i) = i + 163 := by
  intro i hi
  have hi' : i < 229 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 163 ≤ n → n ≤ 391 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 163), ?_⟩
  have h := M_ok (n - 163) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 163 ≤ n → n + 163 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 163 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 163 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (163 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4591415
