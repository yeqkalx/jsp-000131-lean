import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 12, 13, 16}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 12, 13, 16}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `243` entries for the `11` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·152 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38121316

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 12, 13, 16}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 152

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (12, 1), (13, 1),
   (16, 1), (3, 3), (8, 2), (3, 4), (12, 2),
   (13, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (12, 1), (13, 1),
   (16, 1), (3, 3), (8, 2), (3, 4), (12, 2),
   (13, 2), (3, 5), (16, 2), (8, 3), (3, 6),
   (12, 3), (3, 7), (13, 3), (8, 4), (16, 3),
   (3, 8), (3, 9), (12, 4), (13, 4), (8, 5),
   (3, 10), (16, 4), (3, 11), (12, 5), (8, 6),
   (13, 5), (3, 12), (16, 5), (3, 13), (8, 7),
   (12, 6), (3, 14), (13, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 394 + 152 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     255, 351, 374, 515, 367, 375, 380, 521, 379, 381, 390, 545,
     417, 391, 382, 404, 395, 383, 405, 547, 419, 409, 398, 406,
     425, 399, 407, 412, 450, 411, 413, 436, 427, 429, 437, 414,
     465, 441, 415, 438, 455, 431, 439, 444, 461, 443, 445, 483,
     473, 462, 470, 446, 463, 471, 447, 603, 475, 477, 500, 491,
     493, 501, 478, 633]
  , [     505, 479, 502, 623, 495, 503, 508, 635, 507, 509, 1110, 673,
     647, 638, 510, 651, 639, 511, 772, 675, 665, 654, 662, 681,
     655, 663, 668, 706, 667, 669, 692, 683, 685, 693, 670, 721,
     697, 671, 694, 711, 687, 695, 700, 717, 699, 701, 739, 729,
     718, 726, 702, 719, 727, 703, 799, 731, 733, 756, 747, 749,
     757, 734, 829, 761]
  , [     735, 758, 854, 751, 759, 764, 831, 763, 765, 861, 884, 875,
     877, 766, 862, 1311, 767, 863, 886, 1259, 879, 887, 892, 1341,
     891, 893, 902, 1366, 929, 903, 894, 916, 907, 895, 917, 1396,
     931, 921, 910, 918, 937, 911, 919, 924, 962, 923, 925, 948,
     939, 941, 949, 926, 977, 953, 927, 950, 967, 943, 951, 956,
     973, 955, 957, 995]
  , [     985, 974, 982, 958, 975, 983, 959, 1437, 987, 989, 1012, 1003,
     1005, 1013, 990, 1439, 1017, 991, 1014, 1463, 1007, 1015, 1020, 1469,
     1019, 1021, 1486, 1494, 1470, 1487, 1022, 1471, 1627, 1023, 1501, 1524,
     1515, 1517, 1525, 1502, 1657, 1529, 1503, 1526, 1647, 1519, 1527, 1532,
     1659, 1531, 1533]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 243,
    maskSum lsU (getMask i) = i + 152 := by decide

theorem M_ok : ∀ i ∈ Finset.range 243,
    maskSum lsU (getMask i) = i + 152 := by
  intro i hi
  have hi' : i < 243 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 152 ≤ n → n ≤ 394 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 152), ?_⟩
  have h := M_ok (n - 152) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 152 ≤ n → n + 152 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 152 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 152 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (152 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base38121316
