import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 9, 10, 12, 20}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 9, 10, 12, 20}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `281` entries for the `11` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·108 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base39101220

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 9, 10, 12, 20}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 108

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (10, 1), (12, 1),
   (20, 1), (3, 3), (3, 4), (9, 2), (10, 2),
   (12, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (10, 1), (12, 1),
   (20, 1), (3, 3), (3, 4), (9, 2), (10, 2),
   (12, 2), (3, 5), (20, 2), (3, 6), (9, 3),
   (10, 3), (12, 3), (3, 7), (3, 8), (9, 4),
   (20, 3), (10, 4), (3, 9), (12, 4), (3, 10),
   (9, 5), (10, 5), (20, 4), (3, 11), (12, 5),
   (3, 12), (9, 6), (10, 6), (3, 13), (12, 6),
   (20, 5), (3, 14), (9, 7), (10, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 388 + 108 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     192, 142, 162, 150, 143, 163, 151, 155, 177, 194, 200, 166,
     170, 158, 167, 171, 159, 179, 185, 202, 224, 174, 203, 182,
     175, 217, 183, 187, 206, 226, 214, 207, 227, 190, 219, 241,
     191, 569, 230, 234, 222, 231, 235, 223, 243, 249, 571, 590,
     238, 598, 246, 239, 574, 247, 251, 575, 1056, 385, 618, 606,
     254, 619, 607, 255]
  , [     392, 1058, 387, 393, 1059, 401, 623, 1073, 390, 394, 416, 391,
     395, 417, 403, 409, 1075, 448, 398, 418, 406, 399, 419, 407,
     411, 433, 450, 456, 422, 426, 414, 423, 427, 415, 435, 441,
     458, 480, 430, 459, 438, 431, 473, 439, 443, 462, 482, 470,
     463, 483, 446, 475, 497, 447, 697, 486, 490, 478, 487, 491,
     479, 499, 505, 699]
  , [     718, 494, 726, 502, 495, 702, 503, 507, 703, 1184, 742, 746,
     734, 510, 747, 735, 511, 761, 1186, 1174, 750, 1187, 758, 751,
     1201, 759, 763, 1190, 1194, 897, 1191, 1195, 766, 1203, 1209, 767,
     904, 1198, 899, 905, 1199, 913, 1207, 1211, 902, 906, 928, 903,
     907, 929, 915, 921, 1215, 960, 910, 930, 918, 911, 931, 919,
     923, 945, 962, 968]
  , [     934, 938, 926, 935, 939, 927, 947, 953, 970, 992, 942, 971,
     950, 943, 985, 951, 955, 974, 994, 982, 975, 995, 958, 987,
     1009, 959, 1440, 998, 1002, 990, 999, 1003, 991, 1011, 1017, 1442,
     1430, 1006, 1443, 1014, 1007, 1457, 1015, 1019, 1446, 1450, 1438, 1447,
     1451, 1022, 1459, 1465, 1023, 1504, 1454, 1483, 1462, 1455, 1497, 1463,
     1467, 1486, 1506, 1494]
  , [     1487, 1507, 1470, 1499, 1521, 1471, 1721, 1510, 1514, 1502, 1511, 1515,
     1503, 1523, 1529, 1723, 1742, 1518, 1750, 1526, 1519, 1726, 1527, 1531,
     1727]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 281,
    maskSum lsU (getMask i) = i + 108 := by decide

theorem M_ok : ∀ i ∈ Finset.range 281,
    maskSum lsU (getMask i) = i + 108 := by
  intro i hi
  have hi' : i < 281 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 108 ≤ n → n ≤ 388 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 108), ?_⟩
  have h := M_ok (n - 108) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 108 ≤ n → n + 108 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 108 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 108 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (108 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base39101220
