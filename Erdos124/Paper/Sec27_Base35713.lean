import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 7, 13}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 7, 13}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `288` entries for the `11` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·113 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base35713

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 7, 13}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 113

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (7, 1), (3, 2), (13, 1),
   (5, 2), (3, 3), (7, 2), (3, 4), (5, 3),
   (13, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (7, 1), (3, 2), (13, 1),
   (5, 2), (3, 3), (7, 2), (3, 4), (5, 3),
   (13, 2), (3, 5), (7, 3), (5, 4), (3, 6),
   (3, 7), (13, 3), (7, 4), (5, 5), (3, 8),
   (5, 6), (7, 5), (3, 9), (13, 4), (3, 10),
   (5, 7), (7, 6), (3, 11), (13, 5), (5, 8),
   (3, 12), (7, 7), (3, 13), (5, 9), (3, 14),
   (13, 6), (7, 8), (5, 10), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 400 + 113 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     223, 240, 234, 231, 236, 235, 242, 237, 244, 238, 248, 245,
     239, 246, 302, 250, 247, 252, 251, 335, 253, 311, 254, 315,
     348, 255, 392, 318, 355, 350, 319, 394, 351, 368, 362, 359,
     364, 363, 370, 365, 372, 366, 376, 373, 367, 374, 412, 378,
     375, 380, 379, 414, 381, 456, 382, 432, 426, 383, 428, 427,
     434, 429, 436, 430]
  , [     440, 437, 431, 438, 463, 442, 439, 444, 443, 476, 445, 650,
     446, 483, 478, 447, 620, 479, 496, 490, 487, 492, 491, 498,
     493, 500, 494, 504, 501, 495, 502, 670, 506, 503, 508, 507,
     682, 509, 684, 510, 690, 685, 511, 686, 696, 693, 687, 694,
     719, 698, 695, 700, 699, 732, 701, 1162, 702, 739, 734, 703,
     1132, 735, 752, 746]
  , [     743, 748, 747, 754, 749, 756, 750, 760, 757, 751, 758, 814,
     762, 759, 764, 763, 847, 765, 823, 766, 827, 860, 767, 904,
     830, 867, 862, 831, 906, 863, 880, 874, 871, 876, 875, 882,
     877, 884, 878, 888, 885, 879, 886, 924, 890, 887, 892, 891,
     926, 893, 968, 894, 944, 938, 895, 940, 939, 946, 941, 948,
     942, 952, 949, 943]
  , [     950, 975, 954, 951, 956, 955, 988, 957, 1418, 958, 995, 990,
     959, 1388, 991, 1008, 1002, 999, 1004, 1003, 1010, 1005, 1012, 1006,
     1016, 1013, 1007, 1014, 1438, 1018, 1015, 1020, 1019, 1450, 1021, 1452,
     1022, 1458, 1453, 1023, 1454, 1464, 1461, 1455, 1462, 1487, 1466, 1463,
     1468, 1467, 1500, 1469, 1674, 1470, 1507, 1502, 1471, 1644, 1503, 1520,
     1514, 1511, 1516, 1515]
  , [     1522, 1517, 1524, 1518, 1528, 1525, 1519, 1526, 1694, 1530, 1527, 1532,
     1531, 1706, 1533, 1708, 1534, 1714, 1709, 1535, 1710, 1720, 1717, 1711,
     1718, 1743, 1722, 1719, 1724, 1723, 1756, 1725]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 288,
    maskSum lsU (getMask i) = i + 113 := by decide

theorem M_ok : ∀ i ∈ Finset.range 288,
    maskSum lsU (getMask i) = i + 113 := by
  intro i hi
  have hi' : i < 288 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 113 ≤ n → n ≤ 400 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 113), ?_⟩
  have h := M_ok (n - 113) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 113 ≤ n → n + 113 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 113 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 113 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (113 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base35713
