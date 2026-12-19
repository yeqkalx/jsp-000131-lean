import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 10, 14}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 10, 14}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `428` entries for the `11` smallest labels of the row; the remaining
`25` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·156 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base371014

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 10, 14}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 156

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (10, 1), (14, 1),
   (3, 3), (7, 2), (3, 4), (10, 2), (14, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (10, 1), (14, 1),
   (3, 3), (7, 2), (3, 4), (10, 2), (14, 2),
   (3, 5), (7, 3), (3, 6), (10, 3), (3, 7),
   (7, 4), (14, 3), (3, 8), (10, 4), (7, 5),
   (3, 9), (14, 4), (3, 10), (10, 5), (7, 6),
   (3, 11), (3, 12), (14, 5), (7, 7), (10, 6),
   (3, 13), (3, 14), (7, 8), (14, 6), (10, 7),
   (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 583 + 156 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     206, 217, 314, 207, 214, 218, 329, 215, 219, 326, 221, 227,
     327, 229, 222, 240, 340, 223, 234, 334, 231, 235, 242, 237,
     244, 243, 343, 238, 249, 349, 239, 246, 250, 350, 247, 251,
     351, 253, 393, 359, 363, 254, 365, 372, 255, 395, 366, 377,
     404, 367, 374, 378, 409, 375, 379, 406, 381, 522, 407, 411,
     382, 413, 419, 383]
  , [     421, 414, 432, 537, 415, 426, 534, 423, 427, 434, 429, 436,
     435, 449, 430, 441, 542, 431, 438, 442, 451, 439, 443, 457,
     445, 557, 454, 458, 446, 455, 459, 447, 461, 468, 467, 579,
     462, 473, 585, 463, 470, 474, 586, 471, 475, 587, 477, 483,
     596, 485, 478, 496, 601, 479, 490, 598, 487, 491, 498, 493,
     500, 499, 611, 494]
  , [     505, 606, 495, 502, 506, 618, 503, 507, 619, 509, 621, 628,
     627, 510, 622, 633, 511, 623, 630, 634, 665, 631, 635, 662,
     637, 777, 663, 667, 638, 669, 675, 639, 677, 670, 688, 788,
     671, 682, 782, 679, 683, 690, 685, 692, 691, 705, 686, 697,
     797, 687, 694, 698, 707, 695, 699, 713, 701, 1133, 710, 714,
     702, 711, 715, 703]
  , [     717, 724, 723, 1177, 718, 729, 826, 719, 726, 730, 841, 727,
     731, 838, 733, 739, 839, 741, 734, 752, 852, 735, 746, 846,
     743, 747, 754, 749, 756, 755, 855, 750, 761, 861, 751, 758,
     762, 862, 759, 763, 863, 765, 905, 871, 875, 766, 877, 884,
     767, 907, 878, 889, 916, 879, 886, 890, 921, 887, 891, 918,
     893, 1245, 919, 923]
  , [     894, 925, 931, 895, 933, 926, 944, 1255, 927, 938, 1261, 935,
     939, 946, 941, 948, 947, 961, 942, 953, 1374, 943, 950, 954,
     963, 951, 955, 969, 957, 1389, 966, 970, 958, 967, 971, 959,
     973, 980, 979, 1433, 974, 985, 1430, 975, 982, 986, 1435, 983,
     987, 1443, 989, 995, 1438, 997, 990, 1008, 1450, 991, 1002, 1451,
     999, 1003, 1010, 1005]
  , [     1012, 1011, 1465, 1006, 1017, 1462, 1007, 1014, 1018, 1467, 1015, 1019,
     1581, 1021, 1482, 1470, 1479, 1022, 1471, 1485, 1023, 1491, 1603, 1486,
     1497, 1609, 1487, 1494, 1498, 1610, 1495, 1499, 1611, 1501, 1507, 1620,
     1509, 1502, 1520, 1625, 1503, 1514, 1622, 1511, 1515, 1522, 1517, 1524,
     1523, 1635, 1518, 1529, 1630, 1519, 1526, 1530, 1642, 1527, 1531, 1643,
     1533, 1645, 1652, 1651]
  , [     1534, 1646, 1657, 1535, 1647, 1654, 1658, 1689, 1655, 1659, 1686, 1661,
     1801, 1687, 1691, 1662, 1693, 1699, 1663, 1701, 1694, 1712, 1812, 1695,
     1706, 1806, 1703, 1707, 1714, 1709, 1716, 1715, 1729, 1710, 1721, 1821,
     1711, 1718, 1722, 1731, 1719, 1723, 1737, 1725]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 428,
    maskSum lsU (getMask i) = i + 156 := by decide

theorem M_ok : ∀ i ∈ Finset.range 428,
    maskSum lsU (getMask i) = i + 156 := by
  intro i hi
  have hi' : i < 428 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 156 ≤ n → n ≤ 583 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base371014
