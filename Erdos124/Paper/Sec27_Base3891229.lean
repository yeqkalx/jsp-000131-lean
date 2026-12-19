import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 9, 12, 29}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 9, 12, 29}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `276` entries for the `11` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·96 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3891229

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 9, 12, 29}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 96

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (9, 1), (12, 1),
   (3, 3), (29, 1), (8, 2), (3, 4), (9, 2),
   (12, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (9, 1), (12, 1),
   (3, 3), (29, 1), (8, 2), (3, 4), (9, 2),
   (12, 2), (3, 5), (8, 3), (3, 6), (9, 3),
   (29, 2), (12, 3), (3, 7), (8, 4), (3, 8),
   (9, 4), (3, 9), (12, 4), (29, 3), (8, 5),
   (3, 10), (9, 5), (3, 11), (12, 5), (8, 6),
   (3, 12), (9, 6), (29, 4), (3, 13), (8, 7),
   (12, 6), (3, 14), (9, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 371 + 96 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     151, 127, 262, 162, 164, 194, 158, 165, 195, 159, 177, 270,
     166, 172, 198, 167, 173, 199, 179, 181, 211, 174, 322, 206,
     175, 188, 207, 183, 189, 215, 221, 326, 226, 190, 327, 222,
     191, 339, 223, 241, 334, 230, 236, 335, 231, 237, 343, 243,
     245, 354, 238, 1025, 350, 239, 252, 351, 247, 253, 358, 364,
     387, 359, 254, 1041]
  , [     371, 255, 390, 366, 1031, 391, 367, 380, 403, 375, 381, 398,
     416, 771, 399, 382, 1047, 407, 383, 774, 418, 420, 450, 414,
     421, 451, 415, 433, 782, 422, 428, 454, 423, 429, 455, 435,
     437, 467, 430, 834, 462, 431, 444, 463, 439, 445, 471, 477,
     838, 482, 446, 839, 478, 447, 851, 479, 497, 846, 486, 492,
     847, 487, 493, 855]
  , [     499, 501, 866, 494, 1159, 862, 495, 508, 863, 503, 509, 870,
     876, 899, 871, 510, 1175, 883, 511, 902, 878, 1218, 903, 879,
     892, 915, 887, 893, 910, 928, 1222, 911, 894, 1223, 919, 895,
     1235, 930, 932, 962, 926, 933, 963, 927, 945, 1239, 934, 940,
     966, 935, 941, 967, 947, 949, 979, 942, 1358, 974, 943, 956,
     975, 951, 957, 983]
  , [     989, 1378, 994, 958, 1374, 990, 959, 1375, 991, 1009, 1382, 998,
     1004, 1383, 999, 1005, 1395, 1011, 1013, 1390, 1006, 1415, 1391, 1007,
     1020, 1399, 1015, 1021, 1440, 1795, 1423, 1406, 1022, 1431, 1407, 1023,
     1442, 1444, 1474, 1438, 1445, 1475, 1439, 1457, 1806, 1446, 1452, 1478,
     1447, 1453, 1479, 1459, 1461, 1491, 1454, 1858, 1486, 1455, 1468, 1487,
     1463, 1469, 1495, 1501]
  , [     1862, 1506, 1470, 1863, 1502, 1471, 1875, 1503, 1521, 1870, 1510, 1516,
     1871, 1511, 1517, 1879, 1523, 1525, 1890, 1518]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 276,
    maskSum lsU (getMask i) = i + 96 := by decide

theorem M_ok : ∀ i ∈ Finset.range 276,
    maskSum lsU (getMask i) = i + 96 := by
  intro i hi
  have hi' : i < 276 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 96 ≤ n → n ≤ 371 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 96), ?_⟩
  have h := M_ok (n - 96) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 96 ≤ n → n + 96 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 96 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 96 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (96 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3891229
