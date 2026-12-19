import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 9, 11, 12, 20}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 9, 11, 12, 20}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `281` entries for the `11` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·119 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base39111220

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 9, 11, 12, 20}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 119

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (11, 1), (12, 1),
   (20, 1), (3, 3), (3, 4), (9, 2), (11, 2),
   (12, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (9, 1), (11, 1), (12, 1),
   (20, 1), (3, 3), (3, 4), (9, 2), (11, 2),
   (12, 2), (3, 5), (20, 2), (3, 6), (9, 3),
   (11, 3), (12, 3), (3, 7), (3, 8), (9, 4),
   (20, 3), (11, 4), (3, 9), (12, 4), (3, 10),
   (9, 5), (20, 4), (11, 5), (3, 11), (12, 5),
   (3, 12), (9, 6), (3, 13), (11, 6), (12, 6),
   (20, 5), (3, 14), (9, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 399 + 119 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     166, 195, 170, 158, 209, 171, 159, 198, 185, 202, 199, 174,
     182, 211, 175, 183, 521, 187, 206, 214, 232, 207, 215, 190,
     219, 523, 191, 230, 537, 234, 222, 526, 235, 223, 527, 249,
     553, 539, 238, 246, 550, 239, 247, 384, 251, 555, 385, 582,
     569, 586, 254, 558, 386, 255, 392, 387, 1064, 393, 401, 598,
     616, 390, 599, 394]
  , [     391, 1066, 395, 403, 1067, 409, 448, 1081, 398, 406, 424, 399,
     407, 425, 411, 450, 1083, 422, 451, 426, 414, 465, 427, 415,
     454, 441, 458, 455, 430, 438, 467, 431, 439, 649, 443, 462,
     470, 488, 463, 471, 446, 475, 651, 447, 486, 665, 490, 478,
     654, 491, 479, 655, 505, 681, 667, 494, 502, 678, 495, 503,
     670, 507, 683, 671]
  , [     710, 697, 714, 510, 686, 694, 511, 687, 695, 1192, 699, 718,
     726, 744, 719, 727, 702, 731, 1194, 703, 742, 1195, 746, 734,
     1209, 747, 735, 1198, 761, 1235, 1199, 750, 758, 1211, 751, 759,
     896, 763, 1239, 897, 1243, 1547, 1215, 766, 1561, 898, 767, 904,
     899, 1247, 905, 913, 1577, 1563, 902, 1270, 906, 903, 1271, 907,
     915, 1579, 921, 960]
  , [     1593, 910, 918, 936, 911, 919, 937, 923, 962, 1417, 934, 963,
     938, 926, 977, 939, 927, 966, 953, 970, 967, 942, 950, 979,
     943, 951, 1448, 955, 974, 982, 1000, 975, 983, 958, 987, 1450,
     959, 998, 1451, 1002, 990, 1465, 1003, 991, 1454, 1017, 1491, 1455,
     1006, 1014, 1467, 1007, 1015, 1512, 1019, 1495, 1470, 1499, 1675, 1471,
     1022, 1689, 1514, 1023]
  , [     1678, 1515, 1503, 1679, 1529, 1705, 1691, 1518, 1526, 1702, 1519, 1527,
     1694, 1531, 1707, 1695, 1734, 1721, 1738, 1534, 1710, 1718, 1535, 1711,
     1719]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 281,
    maskSum lsU (getMask i) = i + 119 := by decide

theorem M_ok : ∀ i ∈ Finset.range 281,
    maskSum lsU (getMask i) = i + 119 := by
  intro i hi
  have hi' : i < 281 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 119 ≤ n → n ≤ 399 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base39111220
