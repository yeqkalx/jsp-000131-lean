import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 11, 12, 21}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 11, 12, 21}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `264` entries for the `11` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·119 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38111221

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 11, 12, 21}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 119

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (11, 1), (12, 1),
   (21, 1), (3, 3), (8, 2), (3, 4), (11, 2),
   (12, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (11, 1), (12, 1),
   (21, 1), (3, 3), (8, 2), (3, 4), (11, 2),
   (12, 2), (3, 5), (21, 2), (8, 3), (3, 6),
   (11, 3), (12, 3), (3, 7), (8, 4), (3, 8),
   (21, 3), (11, 4), (3, 9), (12, 4), (8, 5),
   (3, 10), (11, 5), (3, 11), (21, 4), (12, 5),
   (8, 6), (3, 12), (3, 13), (11, 6), (8, 7),
   (12, 6), (21, 5), (3, 14), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 382 + 119 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     187, 189, 228, 207, 215, 229, 190, 221, 241, 191, 230, 302,
     222, 231, 244, 223, 237, 245, 317, 249, 335, 238, 246, 318,
     239, 247, 319, 251, 253, 350, 359, 372, 351, 254, 373, 388,
     255, 387, 366, 374, 393, 367, 375, 390, 379, 381, 391, 404,
     395, 397, 382, 558, 409, 383, 398, 406, 420, 399, 407, 421,
     411, 413, 433, 574]
  , [     422, 453, 414, 423, 436, 415, 429, 437, 458, 441, 468, 430,
     438, 469, 431, 439, 649, 443, 445, 484, 463, 471, 485, 446,
     477, 497, 447, 486, 665, 478, 487, 500, 479, 493, 501, 677,
     505, 669, 494, 502, 678, 495, 503, 679, 507, 509, 685, 693,
     714, 697, 510, 686, 694, 511, 687, 695, 1167, 699, 701, 740,
     719, 727, 741, 702]
  , [     733, 753, 703, 742, 814, 734, 743, 756, 735, 749, 757, 829,
     761, 847, 750, 758, 830, 751, 759, 831, 763, 765, 862, 871,
     884, 863, 766, 885, 900, 767, 899, 878, 886, 905, 879, 887,
     902, 891, 893, 903, 916, 907, 909, 894, 1277, 921, 895, 910,
     918, 932, 911, 919, 933, 923, 925, 945, 1417, 934, 965, 926,
     935, 948, 927, 941]
  , [     949, 970, 953, 980, 942, 950, 981, 943, 951, 1423, 955, 957,
     996, 975, 983, 997, 958, 989, 1009, 959, 998, 1439, 990, 999,
     1012, 991, 1005, 1013, 1462, 1017, 1455, 1006, 1014, 1467, 1007, 1015,
     1487, 1019, 1021, 1470, 1501, 1521, 1471, 1022, 1689, 1502, 1023, 1524,
     1503, 1517, 1525, 1701, 1529, 1693, 1518, 1526, 1702, 1519, 1527, 1703,
     1531, 1533, 1709, 1717]
  , [     1738, 1721, 1534, 1710, 1718, 1535, 1711, 1719]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 264,
    maskSum lsU (getMask i) = i + 119 := by decide

theorem M_ok : ∀ i ∈ Finset.range 264,
    maskSum lsU (getMask i) = i + 119 := by
  intro i hi
  have hi' : i < 264 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 119 ≤ n → n ≤ 382 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 119), ?_⟩
  have h := M_ok (n - 119) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 119 ≤ n → n + 119 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 119 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 119 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (119 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base38111221
