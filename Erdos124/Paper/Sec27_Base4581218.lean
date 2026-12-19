import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 8, 12, 18}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 8, 12, 18}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `268` entries for the `11` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·109 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4581218

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 8, 12, 18}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 109

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (12, 1), (4, 2),
   (18, 1), (5, 2), (4, 3), (8, 2), (5, 3),
   (12, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (12, 1), (4, 2),
   (18, 1), (5, 2), (4, 3), (8, 2), (5, 3),
   (12, 2), (4, 4), (18, 2), (8, 3), (5, 4),
   (4, 5), (12, 3), (5, 5), (4, 6), (8, 4),
   (18, 3), (5, 6), (4, 7), (12, 4), (8, 5),
   (4, 8), (5, 7), (18, 4), (12, 5), (4, 9),
   (8, 6), (5, 8), (4, 10), (18, 5), (5, 9),
   (8, 7), (12, 6), (4, 11), (5, 10)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 376 + 109 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     159, 181, 175, 226, 205, 185, 183, 227, 213, 188, 187, 230,
     217, 189, 190, 231, 220, 219, 191, 235, 221, 222, 237, 238,
     386, 223, 245, 239, 387, 518, 249, 247, 390, 519, 252, 251,
     391, 416, 253, 254, 395, 417, 418, 255, 398, 420, 419, 405,
     399, 421, 422, 409, 407, 425, 423, 412, 411, 428, 427, 413,
     414, 429, 430, 559]
  , [     415, 437, 431, 482, 461, 441, 439, 483, 469, 444, 443, 486,
     473, 445, 446, 487, 476, 475, 447, 491, 477, 478, 493, 494,
     623, 479, 501, 495, 631, 646, 505, 503, 635, 647, 508, 507,
     638, 651, 509, 510, 639, 654, 676, 511, 661, 655, 677, 678,
     665, 663, 681, 679, 668, 667, 684, 683, 669, 670, 685, 686,
     1166, 671, 693, 687]
  , [     738, 717, 697, 695, 739, 725, 700, 699, 742, 729, 701, 702,
     743, 732, 731, 703, 747, 733, 734, 749, 750, 898, 735, 757,
     751, 899, 1211, 761, 759, 902, 1214, 764, 763, 903, 928, 765,
     766, 907, 929, 930, 767, 910, 932, 931, 917, 911, 933, 934,
     921, 919, 937, 935, 924, 923, 940, 939, 925, 926, 941, 942,
     1422, 927, 949, 943]
  , [     994, 973, 953, 951, 995, 981, 956, 955, 998, 985, 957, 958,
     999, 988, 987, 959, 1003, 989, 990, 1005, 1006, 1465, 991, 1013,
     1007, 1468, 1467, 1017, 1015, 1469, 1470, 1020, 1019, 1499, 1471, 1021,
     1022, 1502, 1517, 1518, 1023, 1503, 1525, 1519, 1655, 1670, 1529, 1527,
     1659, 1671, 1532, 1531, 1662, 1675, 1533, 1534, 1663, 1678, 1700, 1535,
     1685, 1679, 1701, 1702]
  , [     1689, 1687, 1705, 1703, 1692, 1691, 1708, 1707, 1693, 1694, 1709, 1710]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 268,
    maskSum lsU (getMask i) = i + 109 := by decide

theorem M_ok : ∀ i ∈ Finset.range 268,
    maskSum lsU (getMask i) = i + 109 := by
  intro i hi
  have hi' : i < 268 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 109 ≤ n → n ≤ 376 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 109), ?_⟩
  have h := M_ok (n - 109) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 109 ≤ n → n + 109 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 109 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 109 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (109 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4581218
