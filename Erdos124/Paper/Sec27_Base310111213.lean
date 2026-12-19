import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 10, 11, 12, 13}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 10, 11, 12, 13}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `332` entries for the `11` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·100 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base310111213

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 10, 11, 12, 13}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 100

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (10, 1), (11, 1), (12, 1),
   (13, 1), (3, 3), (3, 4), (10, 2), (11, 2),
   (12, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (10, 1), (11, 1), (12, 1),
   (13, 1), (3, 3), (3, 4), (10, 2), (11, 2),
   (12, 2), (13, 2), (3, 5), (3, 6), (10, 3),
   (11, 3), (12, 3), (3, 7), (13, 3), (3, 8),
   (10, 4), (11, 4), (3, 9), (12, 4), (13, 4),
   (3, 10), (10, 5), (11, 5), (3, 11), (12, 5),
   (13, 5), (3, 12), (10, 6), (3, 13), (11, 6),
   (12, 6), (3, 14), (13, 6), (10, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 431 + 100 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     134, 138, 140, 135, 139, 141, 149, 153, 169, 177, 260, 142,
     150, 154, 143, 151, 155, 157, 173, 181, 185, 197, 201, 158,
     174, 182, 159, 175, 183, 187, 189, 203, 205, 213, 217, 233,
     190, 301, 206, 191, 218, 207, 215, 219, 221, 237, 245, 249,
     315, 317, 222, 238, 246, 223, 239, 247, 251, 253, 319, 346,
     335, 343, 347, 254]
  , [     365, 373, 255, 559, 567, 350, 366, 374, 351, 367, 375, 379,
     381, 1039, 590, 575, 602, 384, 382, 603, 385, 383, 629, 633,
     1078, 1055, 386, 388, 392, 387, 389, 393, 401, 417, 1129, 1086,
     390, 394, 396, 391, 395, 397, 405, 409, 425, 433, 1145, 398,
     406, 410, 399, 407, 411, 413, 429, 437, 441, 453, 457, 414,
     430, 438, 415, 431]
  , [     439, 443, 445, 459, 461, 469, 473, 489, 446, 667, 462, 447,
     474, 463, 471, 475, 477, 493, 501, 505, 687, 695, 478, 494,
     502, 479, 495, 503, 507, 509, 813, 718, 703, 730, 719, 510,
     731, 733, 511, 757, 761, 827, 829, 734, 750, 758, 735, 751,
     759, 763, 765, 831, 858, 847, 855, 859, 766, 877, 885, 767,
     1245, 1261, 862, 878]
  , [     886, 863, 879, 887, 891, 893, 1263, 1271, 1275, 1277, 896, 894,
     1359, 897, 895, 1278, 1389, 1397, 1279, 898, 900, 904, 899, 901,
     905, 913, 929, 1403, 1405, 902, 906, 908, 903, 907, 909, 917,
     921, 937, 945, 1657, 910, 918, 922, 911, 919, 923, 925, 941,
     949, 953, 965, 969, 926, 942, 950, 927, 943, 951, 955, 957,
     971, 973, 981, 985]
  , [     1001, 958, 1423, 974, 959, 986, 975, 983, 987, 989, 1005, 1013,
     1017, 1462, 1439, 990, 1006, 1014, 991, 1007, 1015, 1019, 1021, 1513,
     1470, 1691, 1486, 1471, 1022, 1487, 1495, 1023, 1501, 1517, 1525, 1529,
     1711, 1719, 1502, 1518, 1526, 1503, 1519, 1527, 1531, 1533, 1837, 1742,
     1727, 1754, 1743, 1534, 1755, 1757, 1535, 1781, 1785, 1851, 1853, 1758,
     1774, 1782, 1759, 1775]
  , [     1783, 1787, 1789, 1855, 1882, 1871, 1879, 1883, 1790, 1901, 1909, 1791]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 332,
    maskSum lsU (getMask i) = i + 100 := by decide

theorem M_ok : ∀ i ∈ Finset.range 332,
    maskSum lsU (getMask i) = i + 100 := by
  intro i hi
  have hi' : i < 332 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 100 ≤ n → n ≤ 431 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 100), ?_⟩
  have h := M_ok (n - 100) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 100 ≤ n → n + 100 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 100 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 100 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (100 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base310111213
