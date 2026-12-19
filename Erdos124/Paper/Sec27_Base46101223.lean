import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 6, 10, 12, 23}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 6, 10, 12, 23}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `592` entries for the `12` smallest labels of the row; the remaining
`26` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·148 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base46101223

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 6, 10, 12, 23}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 148

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (10, 1), (12, 1), (4, 2),
   (23, 1), (6, 2), (4, 3), (10, 2), (12, 2),
   (6, 3), (4, 4)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (10, 1), (12, 1), (4, 2),
   (23, 1), (6, 2), (4, 3), (10, 2), (12, 2),
   (6, 3), (4, 4), (23, 2), (10, 3), (4, 5),
   (6, 4), (12, 3), (4, 6), (6, 5), (10, 4),
   (23, 3), (4, 7), (12, 4), (6, 6), (4, 8),
   (10, 5), (12, 5), (4, 9), (23, 4), (6, 7),
   (10, 6), (4, 10), (6, 8), (12, 6), (4, 11),
   (23, 5), (10, 7), (6, 9)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 739 + 148 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     223, 237, 325, 238, 326, 245, 330, 239, 327, 250, 331, 247,
     518, 251, 333, 353, 334, 253, 341, 254, 335, 355, 346, 255,
     343, 357, 347, 358, 392, 362, 349, 359, 350, 363, 394, 550,
     351, 365, 395, 366, 542, 373, 397, 367, 398, 378, 405, 375,
     399, 379, 410, 424, 407, 381, 411, 382, 449, 426, 413, 383,
     414, 427, 451, 574]
  , [     415, 429, 453, 430, 454, 437, 458, 431, 455, 442, 459, 439,
     606, 443, 461, 481, 462, 445, 469, 446, 463, 483, 474, 447,
     471, 485, 475, 486, 655, 490, 477, 487, 478, 491, 667, 638,
     479, 493, 669, 494, 670, 501, 707, 495, 671, 506, 709, 503,
     710, 507, 714, 687, 711, 509, 715, 510, 1094, 699, 717, 511,
     718, 701, 725, 702]
  , [     719, 739, 730, 703, 727, 741, 731, 742, 833, 746, 733, 743,
     734, 747, 835, 1126, 735, 749, 837, 750, 838, 757, 842, 751,
     839, 762, 843, 759, 2079, 763, 845, 865, 846, 765, 853, 766,
     847, 867, 858, 767, 855, 869, 859, 870, 904, 874, 861, 871,
     862, 875, 906, 2111, 863, 877, 907, 878, 1222, 885, 909, 879,
     910, 890, 917, 887]
  , [     911, 891, 922, 936, 919, 893, 923, 894, 961, 938, 925, 895,
     926, 939, 963, 1254, 927, 941, 965, 942, 966, 949, 970, 943,
     967, 954, 971, 951, 1350, 955, 973, 993, 974, 957, 981, 958,
     975, 995, 986, 959, 983, 997, 987, 998, 1359, 1002, 989, 999,
     990, 1003, 1371, 1382, 991, 1005, 1373, 1006, 1374, 1013, 1418, 1007,
     1375, 1018, 1419, 1015]
  , [     1566, 1019, 1421, 1391, 1422, 1021, 1429, 1022, 1423, 1403, 1434, 1023,
     1431, 1405, 1435, 1406, 1473, 1450, 1437, 1407, 1438, 1451, 1475, 1598,
     1439, 1453, 1477, 1454, 1478, 1461, 1482, 1455, 1479, 1466, 1483, 1463,
     1630, 1467, 1485, 1505, 1486, 1469, 1493, 1470, 1487, 1507, 1498, 1471,
     1495, 1509, 1499, 1510, 1679, 1514, 1501, 1511, 1502, 1515, 1691, 1662,
     1503, 1517, 1693, 1518]
  , [     1694, 1525, 1731, 1519, 1695, 1530, 1733, 1527, 1734, 1531, 1738, 1711,
     1735, 1533, 1739, 1534, 2510, 1723, 1741, 1535, 1742, 1725, 1749, 1726,
     1743, 1763, 1754, 1727, 1751, 1765, 1755, 1766, 1857, 1770, 1757, 1767,
     1758, 1771, 1859, 2542, 1759, 1773, 1861, 1774, 1862, 1781, 1866, 1775,
     1863, 1786, 1867, 1783, 2759, 1787, 1869, 1889, 1870, 1789, 1877, 1790,
     1871, 1891, 1882, 1791]
  , [     1879, 1893, 1883, 1894, 1928, 1898, 1885, 1895, 1886, 1899, 1930, 2791,
     1887, 1901, 1931, 1902, 2783, 1909, 1933, 1903, 1934, 1914, 1941, 1911,
     1935, 1915, 1946, 1960, 1943, 1917, 1947, 1918, 1985, 1962, 1949, 1919,
     1950, 1963, 1987, 2815, 1951, 1965, 1989, 1966, 1990, 1973, 1994, 1967,
     1991, 1978, 1995, 1975, 2911, 1979, 1997, 2017, 1998, 1981, 2005, 1982,
     1999, 2019, 2010, 1983]
  , [     2007, 2021, 2011, 2022, 2967, 2026, 2013, 2023, 2014, 2027, 2973, 2943,
     2015, 2029, 3011, 2030, 2975, 2037, 3013, 2031, 3014, 2042, 3018, 2039,
     3015, 2043, 3019, 2999, 3398, 2045, 3021, 2046, 3022, 3005, 3029, 2047,
     3023, 3043, 3034, 3007, 3031, 3045, 3035, 3046, 3407, 3050, 3037, 3047,
     3038, 3051, 3419, 3430, 3039, 3053, 3421, 3054, 3422, 3061, 3466, 3055,
     3423, 3066, 3467, 3063]
  , [     3614, 3067, 3469, 3439, 3470, 3069, 3477, 3070, 3471, 3451, 3482, 3071,
     3479, 3453, 3483, 3454, 3521, 3498, 3485, 3455, 3486, 3499, 3523, 3646,
     3487, 3501, 3525, 3502, 3526, 3509, 3530, 3503, 3527, 3514, 3531, 3511,
     3678, 3515, 3533, 3553, 3534, 3517, 3541, 3518, 3535, 3555, 3546, 3519,
     3543, 3557, 3547, 3558, 3727, 3562, 3549, 3559, 3550, 3563, 3739, 3710,
     3551, 3565, 3741, 3566]
  , [     3742, 3573, 3779, 3567, 3743, 3578, 3781, 3575, 3782, 3579, 3786, 3759,
     3783, 3581, 3787, 3582]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 592,
    maskSum lsU (getMask i) = i + 148 := by decide

theorem M_ok : ∀ i ∈ Finset.range 592,
    maskSum lsU (getMask i) = i + 148 := by
  intro i hi
  have hi' : i < 592 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 148 ≤ n → n ≤ 739 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 148), ?_⟩
  have h := M_ok (n - 148) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 148 ≤ n → n + 148 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 148 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 148 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (148 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base46101223
