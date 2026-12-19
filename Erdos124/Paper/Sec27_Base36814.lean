import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 8, 14}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 8, 14}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `277` entries for the `11` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·192 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base36814

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 8, 14}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 192

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (8, 1), (3, 2), (14, 1),
   (3, 3), (6, 2), (8, 2), (3, 4), (14, 2),
   (6, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (8, 1), (3, 2), (14, 1),
   (3, 3), (6, 2), (8, 2), (3, 4), (14, 2),
   (6, 3), (3, 5), (8, 3), (3, 6), (6, 4),
   (3, 7), (14, 3), (8, 4), (3, 8), (6, 5),
   (3, 9), (8, 5), (14, 4), (6, 6), (3, 10),
   (3, 11), (8, 6), (6, 7), (3, 12), (14, 5),
   (3, 13), (6, 8), (8, 7), (3, 14), (14, 6),
   (6, 9), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 468 + 192 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     429, 457, 436, 430, 458, 437, 431, 459, 438, 442, 514, 439,
     443, 515, 445, 463, 480, 446, 474, 481, 447, 475, 482, 477,
     484, 483, 478, 485, 489, 479, 486, 490, 534, 487, 491, 535,
     493, 546, 500, 494, 547, 501, 495, 553, 502, 506, 554, 503,
     507, 555, 509, 557, 585, 510, 558, 586, 511, 559, 587, 566,
     570, 1054, 567, 571]
  , [     1055, 573, 591, 608, 574, 602, 609, 575, 603, 610, 605, 612,
     611, 606, 613, 617, 607, 614, 618, 650, 615, 619, 651, 621,
     653, 628, 622, 654, 629, 623, 655, 630, 634, 666, 631, 635,
     667, 637, 669, 676, 638, 670, 677, 639, 671, 678, 682, 783,
     679, 683, 794, 685, 713, 692, 686, 714, 693, 687, 715, 694,
     698, 799, 695, 699]
  , [     1183, 701, 719, 736, 702, 730, 737, 703, 731, 738, 733, 740,
     739, 734, 741, 745, 735, 742, 746, 847, 743, 747, 858, 749,
     831, 756, 750, 861, 757, 751, 862, 758, 762, 863, 759, 763,
     906, 765, 875, 907, 766, 909, 884, 767, 910, 885, 879, 911,
     886, 890, 922, 887, 891, 923, 893, 925, 932, 894, 926, 933,
     895, 927, 934, 938]
  , [     1422, 935, 939, 1423, 941, 969, 948, 942, 970, 949, 943, 971,
     950, 954, 1438, 951, 955, 1439, 957, 975, 992, 958, 986, 993,
     959, 987, 994, 989, 996, 995, 990, 997, 1001, 991, 998, 1002,
     1467, 999, 1003, 1487, 1005, 1470, 1012, 1006, 1471, 1013, 1007, 1501,
     1014, 1018, 1502, 1015, 1019, 1503, 1021, 1514, 1558, 1022, 1515, 1559,
     1023, 1570, 1524, 1518]
  , [     1571, 1525, 1519, 1577, 1526, 1530, 1578, 1527, 1531, 1579, 1533, 1581,
     1609, 1534, 1582, 1610, 1535, 1583, 1611, 1590, 1594]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 277,
    maskSum lsU (getMask i) = i + 192 := by decide

theorem M_ok : ∀ i ∈ Finset.range 277,
    maskSum lsU (getMask i) = i + 192 := by
  intro i hi
  have hi' : i < 277 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 192 ≤ n → n ≤ 468 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 192), ?_⟩
  have h := M_ok (n - 192) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 192 ≤ n → n + 192 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 192 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 192 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (192 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base36814
