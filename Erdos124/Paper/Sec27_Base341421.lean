import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 4, 14, 21}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 4, 14, 21}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `343` entries for the `11` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·168 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base341421

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 4, 14, 21}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 168

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (14, 1), (4, 2),
   (21, 1), (3, 3), (4, 3), (3, 4), (14, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (14, 1), (4, 2),
   (21, 1), (3, 3), (4, 3), (3, 4), (14, 2),
   (3, 5), (4, 4), (21, 2), (3, 6), (4, 5),
   (3, 7), (14, 3), (4, 6), (3, 8), (21, 3),
   (4, 7), (3, 9), (14, 4), (3, 10), (4, 8),
   (3, 11), (21, 4), (4, 9), (3, 12), (14, 5),
   (4, 10), (3, 13), (21, 5), (4, 11), (3, 14),
   (14, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 510 + 168 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     380, 417, 404, 381, 382, 405, 406, 383, 450, 407, 409, 410,
     424, 452, 411, 425, 412, 433, 434, 413, 414, 428, 458, 415,
     429, 430, 437, 438, 431, 468, 439, 441, 442, 470, 463, 443,
     471, 444, 474, 488, 445, 446, 489, 476, 447, 498, 477, 478,
     492, 523, 479, 493, 494, 501, 502, 495, 533, 503, 505, 506,
     535, 537, 507, 552]
  , [     508, 539, 553, 509, 510, 562, 541, 511, 556, 586, 543, 557,
     558, 565, 566, 559, 596, 567, 569, 570, 598, 591, 571, 599,
     572, 602, 616, 573, 574, 617, 604, 575, 626, 605, 606, 620,
     1044, 607, 621, 622, 629, 630, 623, 1047, 631, 633, 634, 657,
     658, 635, 1052, 636, 673, 660, 637, 638, 661, 662, 639, 706,
     663, 665, 666, 680]
  , [     708, 667, 681, 668, 689, 690, 669, 670, 684, 714, 671, 685,
     686, 693, 694, 687, 724, 695, 697, 698, 726, 719, 699, 727,
     700, 730, 744, 701, 702, 745, 732, 703, 754, 733, 734, 748,
     826, 735, 749, 750, 757, 758, 751, 872, 759, 761, 762, 860,
     831, 763, 861, 764, 876, 1181, 765, 766, 878, 885, 767, 879,
     1205, 887, 889, 890]
  , [     913, 914, 891, 1238, 892, 929, 916, 893, 894, 917, 918, 895,
     962, 919, 921, 922, 936, 964, 923, 937, 924, 945, 946, 925,
     926, 940, 970, 927, 941, 942, 949, 950, 943, 980, 951, 953,
     954, 982, 975, 955, 983, 956, 986, 1000, 957, 958, 1001, 988,
     959, 1010, 989, 990, 1004, 1428, 991, 1005, 1006, 1013, 1014, 1007,
     1431, 1015, 1017, 1018]
  , [     1476, 1435, 1019, 1436, 1020, 1458, 1437, 1021, 1022, 1482, 1439, 1023,
     1454, 1461, 1462, 1455, 1492, 1463, 1465, 1466, 1494, 1487, 1467, 1495,
     1468, 1498, 1512, 1469, 1470, 1513, 1500, 1471, 1522, 1501, 1502, 1516,
     1547, 1503, 1517, 1518, 1525, 1526, 1519, 1557, 1527, 1529, 1530, 1559,
     1561, 1531, 1576, 1532, 1563, 1577, 1533, 1534, 1586, 1565, 1535, 1580,
     1610, 1567, 1581, 1582]
  , [     1589, 1590, 1583, 1620, 1591, 1593, 1594, 1622, 1615, 1595, 1623, 1596,
     1626, 1640, 1597, 1598, 1641, 1628, 1599, 1650, 1629, 1630, 1644]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 343,
    maskSum lsU (getMask i) = i + 168 := by decide

theorem M_ok : ∀ i ∈ Finset.range 343,
    maskSum lsU (getMask i) = i + 168 := by
  intro i hi
  have hi' : i < 343 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 168 ≤ n → n ≤ 510 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 168), ?_⟩
  have h := M_ok (n - 168) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 168 ≤ n → n + 168 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 168 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 168 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (168 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base341421
