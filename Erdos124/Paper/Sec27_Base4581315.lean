import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 8, 13, 15}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 8, 13, 15}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `229` entries for the `11` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·140 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4581315

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 8, 13, 15}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 140

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (13, 1), (15, 1),
   (4, 2), (5, 2), (4, 3), (8, 2), (5, 3),
   (13, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (13, 1), (15, 1),
   (4, 2), (5, 2), (4, 3), (8, 2), (5, 3),
   (13, 2), (15, 2), (4, 4), (8, 3), (5, 4),
   (4, 5), (13, 3), (5, 5), (15, 3), (4, 6),
   (8, 4), (5, 6), (4, 7), (13, 4), (8, 5),
   (15, 4), (4, 8), (5, 7), (4, 9), (8, 6),
   (13, 5), (5, 8), (15, 5), (4, 10), (5, 9),
   (8, 7), (4, 11), (13, 6), (5, 10), (15, 6)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 368 + 140 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     389, 252, 251, 400, 416, 253, 254, 401, 402, 396, 255, 404,
     403, 397, 398, 405, 406, 422, 399, 432, 407, 410, 426, 433,
     412, 411, 427, 436, 413, 414, 430, 437, 438, 415, 431, 459,
     439, 442, 461, 462, 444, 443, 486, 463, 445, 446, 474, 490,
     497, 447, 475, 491, 500, 477, 478, 494, 501, 502, 479, 495,
     1072, 503, 506, 635]
  , [     656, 508, 507, 638, 657, 509, 510, 639, 660, 659, 511, 654,
     661, 662, 678, 655, 688, 663, 666, 682, 689, 668, 667, 683,
     692, 669, 670, 686, 693, 694, 671, 687, 715, 695, 698, 717,
     718, 700, 699, 742, 719, 701, 702, 730, 746, 753, 703, 731,
     747, 756, 733, 734, 750, 757, 758, 735, 751, 900, 759, 762,
     1200, 901, 764, 763]
  , [     912, 928, 765, 766, 913, 914, 908, 767, 916, 915, 909, 910,
     917, 918, 934, 911, 944, 919, 922, 938, 945, 924, 923, 939,
     948, 925, 926, 942, 949, 950, 927, 943, 971, 951, 954, 973,
     974, 956, 955, 998, 975, 957, 958, 986, 1002, 1009, 959, 987,
     1003, 1012, 989, 990, 1006, 1013, 1014, 991, 1007, 1430, 1015, 1018,
     1456, 1431, 1020, 1019]
  , [     1457, 1436, 1021, 1022, 1460, 1437, 1438, 1023, 1461, 1462, 1439, 1455,
     1483, 1463, 1466, 1485, 1486, 1468, 1467, 1510, 1487, 1469, 1470, 1498,
     1514, 1521, 1471, 1499, 1515, 1524, 1501, 1502, 1518, 1525, 1526, 1503,
     1519]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 229,
    maskSum lsU (getMask i) = i + 140 := by decide

theorem M_ok : ∀ i ∈ Finset.range 229,
    maskSum lsU (getMask i) = i + 140 := by
  intro i hi
  have hi' : i < 229 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 140 ≤ n → n ≤ 368 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 140), ?_⟩
  have h := M_ok (n - 140) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 140 ≤ n → n + 140 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 140 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 140 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (140 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4581315
