import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 9, 10, 12, 17}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 9, 10, 12, 17}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `284` entries for the `11` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·105 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base39101217

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 9, 10, 12, 17}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 105

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (10, 1), (12, 1),
   (17, 1), (3, 3), (3, 4), (9, 2), (10, 2),
   (12, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (10, 1), (12, 1),
   (17, 1), (3, 3), (3, 4), (9, 2), (10, 2),
   (12, 2), (3, 5), (17, 2), (3, 6), (9, 3),
   (10, 3), (12, 3), (3, 7), (17, 3), (3, 8),
   (9, 4), (10, 4), (3, 9), (12, 4), (3, 10),
   (9, 5), (17, 4), (10, 5), (3, 11), (12, 5),
   (3, 12), (9, 6), (10, 6), (17, 5), (3, 13),
   (12, 6), (3, 14), (9, 7), (10, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 388 + 105 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     147, 153, 162, 168, 142, 163, 150, 143, 177, 151, 155, 166,
     170, 200, 167, 171, 158, 179, 185, 159, 224, 174, 202, 182,
     175, 203, 183, 187, 217, 226, 232, 206, 227, 190, 207, 241,
     191, 219, 230, 234, 558, 231, 235, 222, 243, 249, 223, 601,
     238, 616, 246, 239, 574, 247, 251, 575, 603, 384, 618, 1057,
     254, 619, 606, 255]
  , [     633, 607, 386, 392, 1059, 387, 393, 1073, 401, 635, 416, 390,
     394, 417, 391, 395, 1075, 403, 409, 418, 424, 398, 419, 406,
     399, 433, 407, 411, 422, 426, 456, 423, 427, 414, 435, 441,
     415, 480, 430, 458, 438, 431, 459, 439, 443, 473, 482, 488,
     462, 483, 446, 463, 497, 447, 475, 486, 490, 686, 487, 491,
     478, 499, 505, 479]
  , [     729, 494, 744, 502, 495, 702, 503, 507, 703, 731, 742, 746,
     1185, 510, 747, 734, 511, 761, 735, 1192, 750, 1187, 758, 751,
     1201, 759, 763, 1190, 1194, 896, 1191, 1195, 766, 1203, 1209, 767,
     1248, 1198, 898, 904, 1199, 899, 905, 1211, 913, 1250, 928, 902,
     906, 929, 903, 907, 1215, 915, 921, 930, 936, 910, 931, 918,
     911, 945, 919, 923]
  , [     934, 938, 968, 935, 939, 926, 947, 953, 927, 992, 942, 970,
     950, 943, 971, 951, 955, 985, 994, 1000, 974, 995, 958, 975,
     1009, 959, 987, 998, 1002, 1441, 999, 1003, 990, 1011, 1017, 991,
     1448, 1006, 1443, 1014, 1007, 1457, 1015, 1019, 1446, 1450, 1480, 1447,
     1451, 1022, 1459, 1465, 1023, 1504, 1454, 1482, 1462, 1455, 1483, 1463,
     1467, 1497, 1506, 1512]
  , [     1486, 1507, 1470, 1487, 1521, 1471, 1499, 1510, 1514, 1710, 1511, 1515,
     1502, 1523, 1529, 1503, 1753, 1518, 1768, 1526, 1519, 1726, 1527, 1531,
     1727, 1755, 1766, 1770]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 284,
    maskSum lsU (getMask i) = i + 105 := by decide

theorem M_ok : ∀ i ∈ Finset.range 284,
    maskSum lsU (getMask i) = i + 105 := by
  intro i hi
  have hi' : i < 284 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 105 ≤ n → n ≤ 388 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base39101217
