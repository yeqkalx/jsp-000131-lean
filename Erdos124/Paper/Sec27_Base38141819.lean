import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 14, 18, 19}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 14, 18, 19}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `343` entries for the `11` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·170 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38141819

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 14, 18, 19}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 170

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (14, 1), (18, 1),
   (19, 1), (3, 3), (8, 2), (3, 4), (14, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (14, 1), (18, 1),
   (19, 1), (3, 3), (8, 2), (3, 4), (14, 2),
   (3, 5), (18, 2), (19, 2), (8, 3), (3, 6),
   (3, 7), (14, 3), (8, 4), (18, 3), (3, 8),
   (19, 3), (3, 9), (8, 5), (14, 4), (3, 10),
   (18, 4), (19, 4), (3, 11), (8, 6), (3, 12),
   (14, 5), (3, 13), (18, 5), (8, 7), (19, 5),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 512 + 170 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     379, 381, 404, 420, 403, 405, 382, 408, 424, 383, 406, 422,
     432, 407, 423, 410, 412, 428, 411, 413, 429, 436, 455, 435,
     414, 430, 440, 415, 431, 438, 484, 467, 439, 462, 442, 444,
     463, 443, 445, 496, 471, 487, 474, 446, 492, 475, 447, 493,
     500, 524, 499, 478, 494, 504, 479, 495, 502, 526, 536, 503,
     527, 506, 508, 560]
  , [     507, 509, 538, 540, 556, 539, 510, 557, 564, 511, 563, 542,
     558, 568, 543, 559, 566, 612, 595, 567, 590, 570, 572, 591,
     571, 573, 624, 599, 615, 602, 574, 620, 603, 575, 621, 628,
     1044, 627, 606, 622, 632, 607, 623, 630, 656, 672, 631, 657,
     634, 636, 1052, 635, 637, 660, 676, 659, 661, 638, 664, 680,
     639, 662, 678, 688]
  , [     663, 679, 666, 668, 684, 667, 669, 685, 692, 711, 691, 670,
     686, 696, 671, 687, 694, 740, 723, 695, 718, 698, 700, 719,
     699, 701, 752, 727, 743, 730, 702, 748, 731, 703, 749, 756,
     823, 755, 734, 750, 760, 735, 751, 758, 855, 871, 759, 830,
     762, 764, 831, 763, 765, 1181, 883, 862, 878, 766, 863, 879,
     767, 912, 928, 887]
  , [     913, 890, 892, 1230, 891, 893, 916, 932, 915, 917, 894, 920,
     936, 895, 918, 934, 944, 919, 935, 922, 924, 940, 923, 925,
     941, 948, 967, 947, 926, 942, 952, 927, 943, 950, 996, 979,
     951, 974, 954, 956, 975, 955, 957, 1008, 983, 999, 986, 958,
     1004, 987, 959, 1005, 1012, 1428, 1011, 990, 1006, 1016, 991, 1007,
     1014, 1430, 1446, 1015]
  , [     1431, 1018, 1020, 1436, 1019, 1021, 1437, 1453, 1460, 1479, 1022, 1438,
     1454, 1023, 1439, 1455, 1462, 1508, 1491, 1463, 1486, 1466, 1468, 1487,
     1467, 1469, 1520, 1495, 1511, 1498, 1470, 1516, 1499, 1471, 1517, 1524,
     1548, 1523, 1502, 1518, 1528, 1503, 1519, 1526, 1550, 1560, 1527, 1551,
     1530, 1532, 1584, 1531, 1533, 1562, 1564, 1580, 1563, 1534, 1581, 1588,
     1535, 1587, 1566, 1582]
  , [     1592, 1567, 1583, 1590, 1636, 1619, 1591, 1614, 1594, 1596, 1615, 1595,
     1597, 1648, 1623, 1639, 1626, 1598, 1644, 1627, 1599, 1645, 1652]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 343,
    maskSum lsU (getMask i) = i + 170 := by decide

theorem M_ok : ∀ i ∈ Finset.range 343,
    maskSum lsU (getMask i) = i + 170 := by
  intro i hi
  have hi' : i < 343 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 170 ≤ n → n ≤ 512 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 170), ?_⟩
  have h := M_ok (n - 170) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 170 ≤ n → n + 170 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 170 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 170 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (170 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base38141819
