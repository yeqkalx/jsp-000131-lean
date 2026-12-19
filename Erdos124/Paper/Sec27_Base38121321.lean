import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 12, 13, 21}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 12, 13, 21}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `264` entries for the `11` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·144 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38121321

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 12, 13, 21}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 144

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (12, 1), (13, 1),
   (21, 1), (3, 3), (8, 2), (3, 4), (12, 2),
   (13, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (12, 1), (13, 1),
   (21, 1), (3, 3), (8, 2), (3, 4), (12, 2),
   (13, 2), (3, 5), (21, 2), (8, 3), (3, 6),
   (12, 3), (3, 7), (13, 3), (8, 4), (3, 8),
   (21, 3), (3, 9), (12, 4), (13, 4), (8, 5),
   (3, 10), (3, 11), (21, 4), (12, 5), (8, 6),
   (13, 5), (3, 12), (3, 13), (8, 7), (12, 6),
   (21, 5), (3, 14), (13, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 407 + 144 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     239, 247, 252, 319, 251, 253, 350, 372, 363, 351, 254, 515,
     387, 255, 366, 374, 393, 367, 375, 380, 519, 379, 381, 404,
     395, 397, 405, 382, 448, 409, 383, 406, 527, 399, 407, 412,
     450, 411, 413, 422, 453, 464, 423, 414, 436, 427, 415, 437,
     455, 460, 441, 430, 438, 469, 431, 439, 444, 462, 443, 445,
     463, 471, 476, 574]
  , [     446, 477, 486, 447, 615, 487, 478, 500, 491, 479, 501, 643,
     633, 505, 494, 502, 623, 495, 503, 508, 635, 507, 509, 651,
     653, 661, 638, 510, 665, 639, 511, 1140, 655, 663, 668, 706,
     667, 669, 678, 709, 720, 679, 670, 692, 683, 671, 693, 711,
     716, 697, 686, 694, 725, 687, 695, 700, 718, 699, 701, 719,
     727, 732, 799, 702]
  , [     733, 742, 703, 814, 743, 734, 756, 747, 735, 757, 827, 829,
     761, 750, 758, 1207, 751, 759, 764, 831, 763, 765, 862, 884,
     875, 863, 766, 1215, 899, 767, 878, 886, 905, 879, 887, 892,
     1341, 891, 893, 916, 907, 909, 917, 894, 960, 921, 895, 918,
     1396, 911, 919, 924, 962, 923, 925, 934, 965, 976, 935, 926,
     948, 939, 927, 949]
  , [     967, 972, 953, 942, 950, 981, 943, 951, 956, 974, 955, 957,
     975, 983, 988, 1437, 958, 989, 998, 959, 1438, 999, 990, 1012,
     1003, 991, 1013, 1465, 1454, 1017, 1006, 1014, 1463, 1007, 1015, 1020,
     1469, 1019, 1021, 1500, 1598, 1470, 1501, 1022, 1471, 1639, 1023, 1502,
     1524, 1515, 1503, 1525, 1667, 1657, 1529, 1518, 1526, 1647, 1519, 1527,
     1532, 1659, 1531, 1533]
  , [     1675, 1677, 1685, 1662, 1534, 1689, 1663, 1535]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 264,
    maskSum lsU (getMask i) = i + 144 := by decide

theorem M_ok : ∀ i ∈ Finset.range 264,
    maskSum lsU (getMask i) = i + 144 := by
  intro i hi
  have hi' : i < 264 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 144 ≤ n → n ≤ 407 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 144), ?_⟩
  have h := M_ok (n - 144) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 144 ≤ n → n + 144 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 144 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 144 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (144 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base38121321
