import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 5, 12, 16}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 5, 12, 16}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `451` entries for the `11` smallest labels of the row; the remaining
`25` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·120 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base351216

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 5, 12, 16}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 120

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (12, 1), (16, 1),
   (5, 2), (3, 3), (3, 4), (5, 3), (12, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (5, 1), (3, 2), (12, 1), (16, 1),
   (5, 2), (3, 3), (3, 4), (5, 3), (12, 2),
   (3, 5), (16, 2), (5, 4), (3, 6), (12, 3),
   (3, 7), (5, 5), (16, 3), (3, 8), (5, 6),
   (3, 9), (12, 4), (3, 10), (16, 4), (5, 7),
   (3, 11), (12, 5), (5, 8), (3, 12), (16, 5),
   (3, 13), (5, 9), (12, 6), (3, 14), (5, 10),
   (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 570 + 120 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     166, 157, 176, 158, 208, 177, 159, 172, 203, 204, 173, 180,
     174, 212, 181, 175, 182, 185, 214, 183, 265, 215, 187, 188,
     219, 220, 189, 230, 190, 240, 222, 191, 241, 223, 236, 278,
     281, 237, 244, 238, 323, 245, 239, 246, 249, 285, 247, 286,
     336, 251, 252, 300, 331, 253, 301, 254, 302, 340, 255, 303,
     310, 313, 342, 311]
  , [     541, 343, 315, 316, 347, 348, 317, 358, 318, 368, 350, 319,
     369, 351, 364, 566, 569, 365, 372, 366, 599, 373, 367, 374,
     377, 385, 375, 386, 624, 379, 380, 388, 607, 381, 389, 382,
     390, 393, 383, 391, 629, 401, 395, 396, 641, 631, 397, 404,
     398, 448, 405, 399, 406, 409, 450, 407, 420, 451, 411, 412,
     657, 422, 413, 432]
  , [     414, 464, 433, 415, 428, 459, 460, 429, 436, 430, 468, 437,
     431, 438, 441, 470, 439, 669, 471, 443, 444, 475, 476, 445,
     486, 446, 496, 478, 447, 497, 479, 492, 694, 697, 493, 500,
     494, 727, 501, 495, 502, 505, 701, 503, 702, 752, 507, 508,
     753, 735, 509, 790, 510, 749, 756, 511, 835, 757, 751, 758,
     761, 797, 759, 798]
  , [     848, 763, 764, 812, 843, 765, 813, 766, 814, 852, 767, 815,
     822, 825, 854, 823, 1143, 855, 827, 828, 859, 860, 829, 870,
     830, 880, 862, 831, 881, 863, 876, 1169, 1163, 877, 884, 878,
     1165, 885, 879, 886, 889, 897, 887, 898, 1218, 891, 892, 900,
     1179, 893, 901, 894, 902, 905, 895, 903, 1201, 913, 907, 908,
     1228, 1197, 909, 916]
  , [     910, 960, 917, 911, 918, 921, 962, 919, 932, 963, 923, 924,
     1244, 934, 925, 944, 926, 976, 945, 927, 940, 971, 972, 941,
     948, 942, 980, 949, 943, 950, 953, 982, 951, 1271, 983, 955,
     956, 987, 988, 957, 998, 958, 1008, 990, 959, 1009, 991, 1004,
     1337, 1366, 1005, 1012, 1006, 1339, 1013, 1007, 1014, 1017, 1382, 1015,
     1392, 1374, 1019, 1020]
  , [     1375, 1388, 1021, 1593, 1022, 1396, 1390, 1023, 1397, 1391, 1398, 1401,
     1409, 1399, 1410, 1648, 1403, 1404, 1412, 1631, 1405, 1413, 1406, 1414,
     1417, 1407, 1415, 1653, 1425, 1419, 1420, 1665, 1655, 1421, 1428, 1422,
     1472, 1429, 1423, 1430, 1433, 1474, 1431, 1444, 1475, 1435, 1436, 1681,
     1446, 1437, 1456, 1438, 1488, 1457, 1439, 1452, 1483, 1484, 1453, 1460,
     1454, 1492, 1461, 1455]
  , [     1462, 1465, 1494, 1463, 1693, 1495, 1467, 1468, 1499, 1500, 1469, 1510,
     1470, 1520, 1502, 1471, 1521, 1503, 1516, 1718, 1721, 1517, 1524, 1518,
     1751, 1525, 1519, 1526, 1529, 1725, 1527, 1726, 1776, 1531, 1532, 1777,
     1759, 1533, 1814, 1534, 1773, 1780, 1535, 1859, 1781, 1775, 1782, 1785,
     1821, 1783, 1822, 1872, 1787, 1788, 1836, 1867, 1789, 1837, 1790, 1838,
     1876, 1791, 1839, 1846]
  , [     1849, 1878, 1847]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 451,
    maskSum lsU (getMask i) = i + 120 := by decide

theorem M_ok : ∀ i ∈ Finset.range 451,
    maskSum lsU (getMask i) = i + 120 := by
  intro i hi
  have hi' : i < 451 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 120 ≤ n → n ≤ 570 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 120), ?_⟩
  have h := M_ok (n - 120) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 120 ≤ n → n + 120 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 120 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 120 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (120 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base351216
