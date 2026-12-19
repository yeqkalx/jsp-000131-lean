import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 8, 12, 13}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 8, 12, 13}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `231` entries for the `11` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·125 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4581213

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 8, 12, 13}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 125

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (12, 1), (13, 1),
   (4, 2), (5, 2), (4, 3), (8, 2), (5, 3),
   (12, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (12, 1), (13, 1),
   (4, 2), (5, 2), (4, 3), (8, 2), (5, 3),
   (12, 2), (13, 2), (4, 4), (8, 3), (5, 4),
   (4, 5), (12, 3), (13, 3), (5, 5), (4, 6),
   (8, 4), (5, 6), (4, 7), (12, 4), (13, 4),
   (8, 5), (4, 8), (5, 7), (12, 5), (4, 9),
   (8, 6), (13, 5), (5, 8), (4, 10), (5, 9),
   (8, 7), (12, 6), (4, 11), (13, 6), (5, 10)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 355 + 125 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     236, 221, 222, 384, 237, 238, 223, 385, 386, 239, 247, 388,
     387, 252, 251, 389, 390, 253, 254, 393, 391, 402, 255, 396,
     395, 403, 534, 397, 398, 406, 535, 421, 399, 407, 539, 425,
     412, 411, 542, 428, 413, 414, 543, 429, 430, 415, 466, 595,
     431, 439, 467, 598, 444, 443, 470, 599, 445, 446, 471, 603,
     489, 447, 475, 606]
  , [     492, 477, 478, 607, 493, 494, 479, 631, 644, 495, 503, 635,
     645, 508, 507, 638, 649, 509, 510, 639, 652, 651, 511, 1153,
     653, 654, 662, 1156, 677, 655, 663, 1157, 681, 668, 667, 1161,
     684, 669, 670, 1164, 685, 686, 671, 722, 1166, 687, 695, 723,
     1167, 700, 699, 726, 1180, 701, 702, 727, 1181, 745, 703, 731,
     1198, 748, 733, 734]
  , [     896, 749, 750, 735, 897, 898, 751, 759, 900, 899, 764, 763,
     901, 902, 765, 766, 905, 903, 914, 767, 908, 907, 915, 1409,
     909, 910, 918, 1412, 933, 911, 919, 1413, 937, 924, 923, 1417,
     940, 925, 926, 1420, 941, 942, 927, 978, 1422, 943, 951, 979,
     1423, 956, 955, 982, 1436, 957, 958, 983, 1437, 1001, 959, 987,
     1454, 1004, 989, 990]
  , [     1455, 1005, 1006, 991, 1468, 1467, 1007, 1015, 1469, 1470, 1020, 1019,
     1513, 1471, 1021, 1022, 1516, 1501, 1502, 1023, 1517, 1518, 1503, 1655,
     1668, 1519, 1527, 1659, 1669, 1532, 1531, 1662, 1673, 1533, 1534, 1663,
     1676, 1675, 1535]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 231,
    maskSum lsU (getMask i) = i + 125 := by decide

theorem M_ok : ∀ i ∈ Finset.range 231,
    maskSum lsU (getMask i) = i + 125 := by
  intro i hi
  have hi' : i < 231 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 125 ≤ n → n ≤ 355 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 125), ?_⟩
  have h := M_ok (n - 125) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 125 ≤ n → n + 125 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 125 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 125 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (125 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4581213
