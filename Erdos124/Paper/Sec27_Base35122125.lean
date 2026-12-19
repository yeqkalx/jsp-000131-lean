import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 12, 21, 25}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 12, 21, 25}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `268` entries for the `11` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·105 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base35122125

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 12, 21, 25}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 105

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (12, 1), (21, 1),
   (5, 2), (25, 1), (3, 3), (3, 4), (5, 3),
   (12, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (12, 1), (21, 1),
   (5, 2), (25, 1), (3, 3), (3, 4), (5, 3),
   (12, 2), (3, 5), (21, 2), (5, 4), (25, 2),
   (3, 6), (12, 3), (3, 7), (5, 5), (3, 8),
   (21, 3), (5, 6), (25, 3), (3, 9), (12, 4),
   (3, 10), (5, 7), (3, 11), (21, 4), (12, 5),
   (5, 8), (25, 4), (3, 12), (3, 13), (5, 9),
   (12, 6), (21, 5), (3, 14), (5, 10), (25, 5),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 372 + 105 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     269, 239, 244, 384, 289, 245, 276, 246, 249, 277, 247, 278,
     281, 251, 252, 294, 297, 253, 284, 254, 391, 285, 255, 286,
     396, 301, 287, 302, 416, 353, 303, 308, 399, 404, 309, 356,
     310, 313, 357, 311, 358, 361, 315, 316, 411, 412, 317, 364,
     318, 428, 365, 319, 366, 415, 430, 367, 372, 431, 436, 373,
     553, 374, 377, 438]
  , [     375, 485, 439, 379, 380, 443, 444, 381, 672, 382, 492, 446,
     383, 493, 447, 494, 566, 569, 495, 500, 614, 617, 501, 572,
     502, 505, 573, 503, 574, 684, 507, 508, 622, 671, 509, 623,
     510, 687, 692, 511, 769, 630, 633, 694, 631, 741, 695, 635,
     636, 699, 700, 637, 777, 638, 748, 702, 639, 749, 703, 750,
     1142, 781, 751, 756]
  , [     896, 801, 757, 788, 758, 761, 789, 759, 790, 793, 763, 764,
     806, 809, 765, 796, 766, 903, 797, 767, 798, 908, 813, 799,
     814, 928, 865, 815, 820, 911, 916, 821, 868, 822, 825, 869,
     823, 870, 873, 827, 828, 923, 924, 829, 876, 830, 940, 877,
     831, 878, 927, 942, 879, 884, 943, 948, 885, 1385, 886, 889,
     950, 887, 997, 951]
  , [     891, 892, 955, 956, 893, 1439, 894, 1004, 958, 895, 1005, 959,
     1006, 1398, 1401, 1007, 1012, 1509, 1463, 1013, 1404, 1014, 1017, 1405,
     1015, 1406, 1516, 1019, 1020, 1517, 1471, 1021, 1590, 1022, 1519, 1524,
     1023, 1641, 1525, 1596, 1526, 1529, 1597, 1527, 1598, 1708, 1531, 1532,
     1646, 1695, 1533, 1647, 1534, 1711, 1716, 1535, 1793, 1654, 1657, 1718,
     1655, 1765, 1719, 1659]
  , [     1660, 1723, 1724, 1661, 1801, 1662, 1772, 1726, 1663, 1773, 1727, 1774]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 268,
    maskSum lsU (getMask i) = i + 105 := by decide

theorem M_ok : ∀ i ∈ Finset.range 268,
    maskSum lsU (getMask i) = i + 105 := by
  intro i hi
  have hi' : i < 268 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 105 ≤ n → n ≤ 372 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 105), ?_⟩
  have h := M_ok (n - 105) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 105 ≤ n → n + 105 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 105 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 105 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (105 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base35122125
