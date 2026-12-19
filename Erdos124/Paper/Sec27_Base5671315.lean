import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {5, 6, 7, 13, 15}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {5, 6, 7, 13, 15}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `357` entries for the `11` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·155 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base5671315

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {5, 6, 7, 13, 15}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 155

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (5, 1), (6, 1), (7, 1), (13, 1), (15, 1),
   (5, 2), (6, 2), (7, 2), (5, 3), (13, 2),
   (6, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (5, 1), (6, 1), (7, 1), (13, 1), (15, 1),
   (5, 2), (6, 2), (7, 2), (5, 3), (13, 2),
   (6, 3), (15, 2), (7, 3), (5, 4), (6, 4),
   (13, 3), (7, 4), (5, 5), (15, 3), (6, 5),
   (5, 6), (7, 5), (13, 4), (6, 6), (15, 4),
   (5, 7), (7, 6), (6, 7), (13, 5), (5, 8),
   (15, 5), (7, 7), (6, 8), (5, 9), (13, 6),
   (7, 8), (5, 10), (6, 9), (15, 6)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 511 + 155 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     289, 255, 292, 279, 282, 284, 291, 293, 294, 283, 285, 286,
     322, 295, 298, 300, 287, 308, 325, 299, 301, 302, 309, 310,
     327, 330, 303, 338, 311, 314, 316, 333, 334, 341, 315, 317,
     318, 335, 356, 343, 346, 319, 355, 357, 358, 347, 349, 350,
     538, 359, 362, 364, 351, 372, 412, 363, 365, 366, 373, 374,
     414, 450, 367, 426]
  , [     375, 378, 380, 453, 427, 429, 379, 381, 382, 455, 458, 431,
     466, 383, 442, 444, 461, 462, 469, 443, 445, 446, 463, 484,
     471, 474, 447, 483, 485, 486, 475, 477, 478, 628, 487, 490,
     492, 479, 500, 630, 491, 493, 494, 501, 502, 634, 636, 495,
     683, 503, 506, 508, 638, 711, 714, 507, 509, 510, 698, 700,
     717, 718, 511, 699]
  , [     701, 702, 719, 740, 727, 730, 703, 739, 741, 742, 731, 733,
     734, 1130, 743, 746, 748, 735, 756, 1133, 747, 749, 750, 757,
     758, 1135, 784, 751, 1146, 759, 762, 764, 786, 788, 1149, 763,
     765, 766, 789, 790, 1151, 801, 767, 804, 791, 794, 796, 803,
     805, 806, 795, 797, 798, 834, 807, 810, 812, 799, 820, 837,
     811, 813, 814, 821]
  , [     822, 839, 842, 815, 850, 823, 826, 828, 845, 846, 853, 827,
     829, 830, 847, 868, 855, 858, 831, 867, 869, 870, 859, 861,
     862, 1279, 871, 874, 876, 863, 884, 924, 875, 877, 878, 885,
     886, 926, 962, 879, 938, 887, 890, 892, 965, 939, 941, 891,
     893, 894, 967, 970, 943, 978, 895, 954, 956, 973, 974, 981,
     955, 957, 958, 975]
  , [     996, 983, 986, 959, 995, 997, 998, 987, 989, 990, 1386, 999,
     1002, 1004, 991, 1012, 1389, 1003, 1005, 1006, 1013, 1014, 1391, 1450,
     1007, 1402, 1015, 1018, 1020, 1453, 1403, 1405, 1019, 1021, 1022, 1455,
     1490, 1407, 1466, 1023, 1485, 1486, 1493, 1467, 1469, 1470, 1487, 1508,
     1495, 1498, 1471, 1507, 1509, 1510, 1499, 1501, 1502, 1652, 1511, 1514,
     1516, 1503, 1524, 1654]
  , [     1515, 1517, 1518, 1525, 1526, 1658, 1660, 1519, 1707, 1527, 1530, 1532,
     1662, 1735, 1738, 1531, 1533, 1534, 1722, 1724, 1741, 1742, 1535, 1723,
     1725, 1726, 1743, 1764, 1751, 1754, 1727, 1763, 1765, 1766, 1755, 1757,
     1758]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 357,
    maskSum lsU (getMask i) = i + 155 := by decide

theorem M_ok : ∀ i ∈ Finset.range 357,
    maskSum lsU (getMask i) = i + 155 := by
  intro i hi
  have hi' : i < 357 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 155 ≤ n → n ≤ 511 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 155), ?_⟩
  have h := M_ok (n - 155) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 155 ≤ n → n + 155 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 155 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 155 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (155 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base5671315
