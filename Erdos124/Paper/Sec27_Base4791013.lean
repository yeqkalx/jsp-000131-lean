import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 7, 9, 10, 13}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 7, 9, 10, 13}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `265` entries for the `11` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·129 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4791013

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 7, 9, 10, 13}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 129

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (7, 1), (9, 1), (10, 1), (13, 1),
   (4, 2), (7, 2), (4, 3), (9, 2), (10, 2),
   (13, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (7, 1), (9, 1), (10, 1), (13, 1),
   (4, 2), (7, 2), (4, 3), (9, 2), (10, 2),
   (13, 2), (4, 4), (7, 3), (9, 3), (10, 3),
   (4, 5), (13, 3), (7, 4), (4, 6), (9, 4),
   (10, 4), (4, 7), (7, 5), (13, 4), (9, 5),
   (4, 8), (10, 5), (7, 6), (4, 9), (13, 5),
   (9, 6), (7, 7), (10, 6), (4, 10), (4, 11),
   (9, 7), (13, 6), (7, 8), (10, 7)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 393 + 129 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     198, 202, 315, 204, 199, 203, 212, 205, 211, 228, 206, 217,
     323, 214, 207, 329, 220, 215, 219, 236, 221, 235, 244, 222,
     243, 339, 238, 223, 345, 246, 239, 335, 252, 247, 251, 347,
     253, 349, 363, 254, 350, 371, 398, 255, 351, 406, 374, 367,
     412, 380, 375, 379, 413, 381, 436, 414, 382, 619, 430, 415,
     383, 438, 431, 607]
  , [     444, 439, 443, 668, 445, 449, 635, 446, 450, 692, 452, 447,
     451, 686, 453, 457, 694, 454, 458, 700, 460, 455, 459, 468,
     461, 467, 484, 462, 473, 708, 470, 463, 1090, 476, 471, 475,
     492, 477, 491, 500, 478, 499, 724, 494, 479, 740, 502, 495,
     835, 508, 503, 507, 732, 509, 731, 748, 510, 747, 756, 734,
     511, 851, 750, 735]
  , [     857, 758, 751, 847, 764, 759, 763, 859, 765, 861, 875, 766,
     862, 883, 910, 767, 863, 918, 886, 879, 924, 892, 887, 891,
     925, 893, 948, 926, 894, 1217, 942, 927, 895, 950, 943, 1215,
     956, 951, 955, 1225, 957, 961, 1226, 958, 962, 1223, 964, 959,
     963, 1235, 965, 969, 1241, 966, 970, 1231, 972, 967, 971, 980,
     973, 979, 996, 974]
  , [     985, 1267, 982, 975, 1247, 988, 983, 987, 1004, 989, 1003, 1012,
     990, 1011, 1373, 1006, 991, 1374, 1014, 1007, 1279, 1020, 1015, 1019,
     1391, 1021, 1404, 1399, 1022, 1437, 1405, 1460, 1023, 1406, 1643, 1454,
     1439, 1407, 1462, 1455, 1631, 1468, 1463, 1467, 1692, 1469, 1473, 1659,
     1470, 1474, 1716, 1476, 1471, 1475, 1710, 1477, 1481, 1718, 1478, 1482,
     1724, 1484, 1479, 1483]
  , [     1492, 1485, 1491, 1508, 1486, 1497, 1732, 1494, 1487]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 265,
    maskSum lsU (getMask i) = i + 129 := by decide

theorem M_ok : ∀ i ∈ Finset.range 265,
    maskSum lsU (getMask i) = i + 129 := by
  intro i hi
  have hi' : i < 265 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 129 ≤ n → n ≤ 393 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 129), ?_⟩
  have h := M_ok (n - 129) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 129 ≤ n → n + 129 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 129 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 129 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (129 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4791013
