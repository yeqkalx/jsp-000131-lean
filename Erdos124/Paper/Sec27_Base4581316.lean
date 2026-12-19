import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 8, 13, 16}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 8, 13, 16}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `260` entries for the `11` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·125 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4581316

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 8, 13, 16}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 125

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (13, 1), (4, 2),
   (16, 1), (5, 2), (4, 3), (8, 2), (5, 3),
   (13, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (13, 1), (4, 2),
   (16, 1), (5, 2), (4, 3), (8, 2), (5, 3),
   (13, 2), (4, 4), (16, 2), (8, 3), (5, 4),
   (4, 5), (13, 3), (5, 5), (4, 6), (8, 4),
   (16, 3), (5, 6), (4, 7), (13, 4), (8, 5),
   (4, 8), (16, 4), (5, 7), (4, 9), (8, 6),
   (13, 5), (5, 8), (4, 10), (16, 5), (5, 9),
   (8, 7), (4, 11), (13, 6), (5, 10)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 384 + 125 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     241, 191, 219, 384, 244, 221, 222, 385, 245, 246, 223, 388,
     387, 247, 250, 389, 390, 252, 251, 400, 391, 253, 254, 401,
     396, 395, 255, 404, 397, 398, 527, 405, 406, 399, 538, 432,
     407, 410, 539, 433, 412, 411, 542, 436, 413, 414, 458, 437,
     438, 415, 459, 590, 439, 442, 462, 591, 444, 443, 463, 602,
     445, 446, 474, 603]
  , [     497, 447, 475, 606, 500, 477, 478, 607, 501, 502, 479, 634,
     645, 503, 506, 635, 656, 508, 507, 638, 657, 509, 510, 639,
     660, 653, 511, 1099, 661, 662, 655, 1102, 688, 663, 666, 1103,
     689, 668, 667, 1114, 692, 669, 670, 714, 693, 694, 671, 715,
     1153, 695, 698, 718, 1156, 700, 699, 719, 1157, 701, 702, 730,
     1168, 753, 703, 731]
  , [     896, 756, 733, 734, 897, 757, 758, 735, 900, 899, 759, 762,
     901, 902, 764, 763, 912, 903, 765, 766, 913, 908, 907, 767,
     916, 909, 910, 1227, 917, 918, 911, 1230, 944, 919, 922, 1231,
     945, 924, 923, 1242, 948, 925, 926, 970, 949, 950, 927, 971,
     1409, 951, 954, 974, 1412, 956, 955, 975, 1413, 957, 958, 986,
     1424, 1009, 959, 987]
  , [     1425, 1012, 989, 990, 1428, 1013, 1014, 991, 1429, 1430, 1015, 1018,
     1456, 1431, 1020, 1019, 1457, 1436, 1021, 1022, 1460, 1437, 1438, 1023,
     1461, 1462, 1439, 1483, 1614, 1463, 1466, 1486, 1615, 1468, 1467, 1487,
     1626, 1469, 1470, 1498, 1627, 1521, 1471, 1499, 1630, 1524, 1501, 1502,
     1631, 1525, 1526, 1503, 1658, 1669, 1527, 1530, 1659, 1680, 1532, 1531,
     1662, 1681, 1533, 1534]
  , [     1663, 1684, 1677, 1535]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 260,
    maskSum lsU (getMask i) = i + 125 := by decide

theorem M_ok : ∀ i ∈ Finset.range 260,
    maskSum lsU (getMask i) = i + 125 := by
  intro i hi
  have hi' : i < 260 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 125 ≤ n → n ≤ 384 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base4581316
