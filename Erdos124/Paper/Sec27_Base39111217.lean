import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 9, 11, 12, 17}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 9, 11, 12, 17}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `284` entries for the `11` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·116 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base39111217

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 9, 11, 12, 17}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 116

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (11, 1), (12, 1),
   (17, 1), (3, 3), (3, 4), (9, 2), (11, 2),
   (12, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (11, 1), (12, 1),
   (17, 1), (3, 3), (3, 4), (9, 2), (11, 2),
   (12, 2), (3, 5), (17, 2), (3, 6), (9, 3),
   (11, 3), (12, 3), (3, 7), (17, 3), (3, 8),
   (9, 4), (11, 4), (3, 9), (12, 4), (3, 10),
   (9, 5), (17, 4), (11, 5), (3, 11), (12, 5),
   (3, 12), (9, 6), (17, 5), (3, 13), (11, 6),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 399 + 116 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     155, 194, 170, 167, 195, 171, 158, 209, 185, 159, 198, 174,
     182, 199, 175, 183, 211, 187, 217, 521, 232, 206, 214, 190,
     207, 215, 191, 219, 523, 234, 231, 537, 235, 222, 526, 249,
     223, 527, 238, 246, 539, 239, 247, 551, 251, 555, 384, 593,
     569, 385, 254, 558, 566, 255, 559, 386, 595, 392, 387, 1065,
     393, 401, 598, 416]
  , [     390, 599, 394, 391, 1067, 395, 403, 1081, 409, 448, 424, 398,
     406, 425, 399, 407, 1083, 411, 450, 426, 423, 451, 427, 414,
     465, 441, 415, 454, 430, 438, 455, 431, 439, 467, 443, 473,
     649, 488, 462, 470, 446, 463, 471, 447, 475, 651, 490, 487,
     665, 491, 478, 654, 505, 479, 655, 494, 502, 667, 495, 503,
     679, 507, 683, 670]
  , [     721, 697, 671, 510, 686, 694, 511, 687, 695, 723, 699, 729,
     1193, 744, 718, 726, 702, 719, 727, 703, 731, 1195, 746, 743,
     1209, 747, 734, 1198, 761, 735, 1199, 750, 758, 1211, 751, 759,
     1256, 763, 1238, 896, 1231, 1239, 897, 766, 1547, 1258, 767, 1561,
     898, 1246, 904, 899, 1247, 905, 913, 1270, 928, 902, 1271, 906,
     903, 1579, 907, 915]
  , [     1593, 921, 960, 936, 910, 918, 937, 911, 919, 1416, 923, 962,
     938, 935, 963, 939, 926, 977, 953, 927, 966, 942, 950, 967,
     943, 951, 979, 955, 985, 1449, 1000, 974, 982, 958, 975, 983,
     959, 987, 1451, 1002, 999, 1465, 1003, 990, 1454, 1017, 991, 1455,
     1006, 1014, 1467, 1007, 1015, 1512, 1019, 1494, 1470, 1487, 1495, 1471,
     1022, 1675, 1514, 1023]
  , [     1689, 1515, 1502, 1678, 1529, 1503, 1679, 1518, 1526, 1691, 1519, 1527,
     1703, 1531, 1707, 1694, 1745, 1721, 1695, 1534, 1710, 1718, 1535, 1711,
     1719, 1747, 1723, 1753]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 284,
    maskSum lsU (getMask i) = i + 116 := by decide

theorem M_ok : ∀ i ∈ Finset.range 284,
    maskSum lsU (getMask i) = i + 116 := by
  intro i hi
  have hi' : i < 284 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 116 ≤ n → n ≤ 399 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 116), ?_⟩
  have h := M_ok (n - 116) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 116 ≤ n → n + 116 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 116 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 116 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (116 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base39111217
