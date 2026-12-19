import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {5, 6, 8, 13, 15}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {5, 6, 8, 13, 15}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `357` entries for the `11` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·163 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base5681315

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {5, 6, 8, 13, 15}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 163

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (5, 1), (6, 1), (8, 1), (13, 1), (15, 1),
   (5, 2), (6, 2), (8, 2), (5, 3), (13, 2),
   (6, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (5, 1), (6, 1), (8, 1), (13, 1), (15, 1),
   (5, 2), (6, 2), (8, 2), (5, 3), (13, 2),
   (6, 3), (15, 2), (8, 3), (5, 4), (6, 4),
   (13, 3), (5, 5), (15, 3), (8, 4), (6, 5),
   (5, 6), (13, 4), (8, 5), (6, 6), (15, 4),
   (5, 7), (8, 6), (6, 7), (13, 5), (5, 8),
   (15, 5), (6, 8), (5, 9), (8, 7), (13, 6),
   (5, 10), (6, 9), (15, 6)]

theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide

theorem D₀_nonempty : D₀.Nonempty := by decide

theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ 11 := by decide

theorem bound_Y : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < Y → p.2 < 11 := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ 11 ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)
  have := pow_ge p.1 h1
  unfold labelWeight at h3
  omega

theorem labelsBelow_Y : labelsBelow D₀ 1 Y =
    (D₀ ×ˢ Finset.range 11).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < Y) :=
  labelsBelow_eq_of_range bound_Y (by decide)

theorem labelsBelow_eq : labelsBelow D₀ 1 Y = lsAll.toFinset := by
  rw [labelsBelow_Y]; decide

theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ 1 Y := by
  rw [labelsBelow_eq]; decide

theorem lsU_nodup : lsU.Nodup := by decide

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 519 + 163 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     293, 251, 304, 253, 254, 297, 295, 305, 300, 255, 308, 299,
     326, 301, 302, 309, 310, 327, 337, 303, 313, 311, 331, 316,
     333, 334, 315, 342, 317, 318, 335, 345, 343, 526, 319, 534,
     357, 347, 368, 349, 350, 361, 359, 369, 364, 351, 372, 363,
     542, 365, 366, 373, 374, 398, 405, 367, 377, 375, 399, 380,
     407, 583, 379, 559]
  , [     381, 382, 432, 413, 414, 425, 383, 433, 428, 415, 436, 427,
     454, 429, 430, 437, 438, 455, 465, 431, 441, 439, 459, 444,
     461, 462, 443, 470, 445, 446, 463, 473, 471, 654, 447, 623,
     485, 475, 496, 477, 478, 489, 487, 497, 492, 479, 500, 491,
     670, 493, 494, 501, 502, 671, 692, 495, 505, 503, 686, 508,
     694, 711, 507, 687]
  , [     509, 510, 715, 700, 717, 718, 511, 726, 701, 702, 719, 729,
     727, 1134, 703, 1142, 741, 731, 752, 733, 734, 745, 743, 753,
     748, 735, 756, 747, 800, 749, 750, 757, 758, 801, 802, 751,
     761, 759, 1195, 764, 1197, 805, 763, 816, 765, 766, 809, 807,
     817, 812, 767, 820, 811, 838, 813, 814, 821, 822, 839, 849,
     815, 825, 823, 843]
  , [     828, 845, 846, 827, 854, 829, 830, 847, 857, 855, 1259, 831,
     1261, 869, 859, 880, 861, 862, 873, 871, 881, 876, 863, 884,
     875, 1275, 877, 878, 885, 886, 910, 917, 879, 889, 887, 911,
     892, 919, 1326, 891, 1334, 893, 894, 944, 925, 926, 937, 895,
     945, 940, 927, 948, 939, 966, 941, 942, 949, 950, 967, 977,
     943, 953, 951, 971]
  , [     956, 973, 974, 955, 982, 957, 958, 975, 985, 983, 1390, 959,
     1398, 997, 987, 1008, 989, 990, 1001, 999, 1009, 1004, 991, 1012,
     1003, 1406, 1005, 1006, 1013, 1014, 1407, 1457, 1007, 1017, 1015, 1451,
     1020, 1453, 1454, 1019, 1462, 1021, 1022, 1455, 1465, 1463, 1483, 1023,
     1485, 1486, 1467, 1494, 1469, 1470, 1487, 1497, 1495, 1678, 1471, 1647,
     1509, 1499, 1520, 1501]
  , [     1502, 1513, 1511, 1521, 1516, 1503, 1524, 1515, 1694, 1517, 1518, 1525,
     1526, 1695, 1716, 1519, 1529, 1527, 1710, 1532, 1718, 1735, 1531, 1711,
     1533, 1534, 1739, 1724, 1741, 1742, 1535, 1750, 1725, 1726, 1743, 1753,
     1751]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 357,
    maskSum lsU (getMask i) = i + 163 := by decide

theorem M_ok : ∀ i ∈ Finset.range 357,
    maskSum lsU (getMask i) = i + 163 := by
  intro i hi
  have hi' : i < 357 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 163 ≤ n → n ≤ 519 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base5681315
