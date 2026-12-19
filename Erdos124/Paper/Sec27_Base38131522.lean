import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 13, 15, 22}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 13, 15, 22}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `287` entries for the `11` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·175 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38131522

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 13, 15, 22}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 175

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (13, 1), (15, 1),
   (22, 1), (3, 3), (8, 2), (3, 4), (13, 2),
   (15, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (13, 1), (15, 1),
   (22, 1), (3, 3), (8, 2), (3, 4), (13, 2),
   (15, 2), (3, 5), (22, 2), (8, 3), (3, 6),
   (3, 7), (13, 3), (15, 3), (8, 4), (3, 8),
   (22, 3), (3, 9), (13, 4), (8, 5), (15, 4),
   (3, 10), (3, 11), (22, 4), (8, 6), (13, 5),
   (3, 12), (15, 5), (3, 13), (8, 7), (3, 14),
   (13, 6), (22, 5), (15, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 461 + 175 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     382, 409, 406, 383, 421, 407, 410, 412, 425, 411, 413, 518,
     423, 426, 428, 414, 427, 429, 415, 437, 440, 459, 430, 441,
     438, 431, 534, 439, 442, 444, 463, 443, 445, 474, 476, 489,
     475, 446, 556, 487, 447, 492, 478, 491, 493, 479, 501, 504,
     566, 494, 505, 502, 495, 572, 503, 506, 508, 602, 507, 509,
     603, 574, 1029, 615]
  , [     510, 620, 606, 511, 621, 607, 629, 632, 1036, 622, 633, 630,
     623, 1045, 631, 634, 636, 658, 635, 637, 659, 661, 664, 773,
     638, 665, 662, 639, 677, 663, 666, 668, 681, 667, 669, 779,
     679, 682, 684, 670, 683, 685, 671, 693, 696, 715, 686, 697,
     694, 687, 795, 695, 698, 700, 719, 699, 701, 730, 732, 745,
     731, 702, 843, 743]
  , [     703, 748, 734, 747, 749, 735, 757, 760, 827, 750, 761, 758,
     751, 859, 759, 762, 764, 831, 763, 765, 875, 877, 863, 885,
     766, 1179, 878, 767, 886, 879, 1196, 887, 890, 892, 914, 891,
     893, 915, 917, 920, 1206, 894, 921, 918, 895, 933, 919, 922,
     924, 937, 923, 925, 1243, 935, 938, 940, 926, 939, 941, 927,
     949, 952, 971, 942]
  , [     953, 950, 943, 1270, 951, 954, 956, 975, 955, 957, 986, 988,
     1001, 987, 958, 1397, 999, 959, 1004, 990, 1003, 1005, 991, 1013,
     1016, 1404, 1006, 1017, 1014, 1007, 1429, 1015, 1018, 1020, 1433, 1019,
     1021, 1445, 1431, 1434, 1436, 1022, 1435, 1437, 1023, 1447, 1450, 1452,
     1438, 1451, 1453, 1439, 1461, 1464, 1483, 1454, 1465, 1462, 1455, 1558,
     1463, 1466, 1468, 1487]
  , [     1467, 1469, 1498, 1500, 1513, 1499, 1470, 1580, 1511, 1471, 1516, 1502,
     1515, 1517, 1503, 1525, 1528, 1590, 1518, 1529, 1526, 1519, 1596, 1527,
     1530, 1532, 1626, 1531, 1533, 1627, 1598]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 287,
    maskSum lsU (getMask i) = i + 175 := by decide

theorem M_ok : ∀ i ∈ Finset.range 287,
    maskSum lsU (getMask i) = i + 175 := by
  intro i hi
  have hi' : i < 287 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 175 ≤ n → n ≤ 461 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 175), ?_⟩
  have h := M_ok (n - 175) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 175 ≤ n → n + 175 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 175 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 175 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (175 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base38131522
