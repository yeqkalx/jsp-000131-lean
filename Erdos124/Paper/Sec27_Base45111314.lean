import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 11, 13, 14}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 11, 13, 14}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `336` entries for the `11` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·116 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base45111314

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 11, 13, 14}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 116

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (11, 1), (13, 1), (14, 1),
   (4, 2), (5, 2), (4, 3), (11, 2), (5, 3),
   (13, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (11, 1), (13, 1), (14, 1),
   (4, 2), (5, 2), (4, 3), (11, 2), (5, 3),
   (13, 2), (14, 2), (4, 4), (5, 4), (4, 5),
   (11, 3), (13, 3), (14, 3), (5, 5), (4, 6),
   (11, 4), (5, 6), (4, 7), (13, 4), (14, 4),
   (4, 8), (5, 7), (11, 5), (4, 9), (13, 5),
   (5, 8), (14, 5), (4, 10), (11, 6), (5, 9),
   (4, 11), (13, 6), (14, 6), (5, 10)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 451 + 116 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     187, 205, 188, 214, 217, 218, 189, 190, 242, 219, 258, 191,
     243, 236, 244, 221, 222, 237, 238, 246, 223, 250, 239, 247,
     274, 251, 290, 252, 275, 268, 276, 253, 254, 269, 270, 278,
     255, 282, 271, 279, 306, 283, 527, 284, 307, 300, 308, 285,
     286, 301, 302, 310, 287, 314, 303, 311, 543, 315, 333, 316,
     342, 345, 346, 317]
  , [     318, 370, 347, 573, 319, 371, 364, 372, 349, 350, 365, 366,
     374, 351, 378, 367, 375, 607, 379, 400, 380, 390, 393, 394,
     381, 382, 418, 395, 403, 383, 404, 651, 408, 397, 398, 406,
     409, 410, 399, 407, 434, 411, 655, 412, 435, 428, 436, 413,
     414, 429, 430, 438, 415, 442, 431, 439, 671, 443, 461, 444,
     470, 473, 474, 445]
  , [     446, 498, 475, 701, 447, 499, 492, 500, 477, 478, 493, 494,
     502, 479, 506, 495, 503, 735, 507, 751, 508, 786, 763, 802,
     509, 510, 780, 788, 765, 511, 781, 782, 790, 767, 794, 783,
     791, 818, 795, 1207, 796, 819, 812, 820, 797, 798, 813, 814,
     822, 799, 826, 815, 823, 1267, 827, 845, 828, 854, 857, 858,
     829, 830, 882, 859]
  , [     1271, 831, 883, 876, 884, 861, 862, 877, 878, 886, 863, 890,
     879, 887, 1306, 891, 912, 892, 902, 905, 906, 893, 894, 930,
     907, 915, 895, 916, 1334, 920, 909, 910, 918, 921, 922, 911,
     919, 946, 923, 1370, 924, 947, 940, 948, 925, 926, 941, 942,
     950, 927, 954, 943, 951, 1398, 955, 973, 956, 982, 985, 986,
     957, 958, 1010, 987]
  , [     1418, 959, 1011, 1004, 1012, 989, 990, 1005, 1006, 1014, 991, 1018,
     1007, 1015, 1434, 1019, 1431, 1020, 1435, 1679, 1436, 1021, 1022, 1460,
     1437, 1438, 1023, 1454, 1462, 1439, 1466, 1455, 1463, 1695, 1467, 1485,
     1468, 1494, 1497, 1498, 1469, 1470, 1522, 1499, 1725, 1471, 1523, 1516,
     1524, 1501, 1502, 1517, 1518, 1526, 1503, 1530, 1519, 1527, 1759, 1531,
     1775, 1532, 1810, 1787]
  , [     1826, 1533, 1534, 1804, 1812, 1789, 1535, 1805, 1806, 1814, 1791, 1818,
     1807, 1815, 1842, 1819]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 336,
    maskSum lsU (getMask i) = i + 116 := by decide

theorem M_ok : ∀ i ∈ Finset.range 336,
    maskSum lsU (getMask i) = i + 116 := by
  intro i hi
  have hi' : i < 336 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 116 ≤ n → n ≤ 451 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 116), ?_⟩
  have h := M_ok (n - 116) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 116 ≤ n → n + 116 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 116 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 116 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (116 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base45111314
