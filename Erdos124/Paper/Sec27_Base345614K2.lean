import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 4, 5, 6, 14}`, `k = 2`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 4, 5, 6, 14}` and the cutoff `k = 2` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `697` entries for the `12` smallest labels of the row; the remaining
`34` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 2` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·299 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base345614K2

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 4, 5, 6, 14}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 299

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 2), (4, 2), (5, 2), (3, 3), (6, 2),
   (4, 3), (3, 4), (5, 3), (14, 2), (6, 3),
   (3, 5), (4, 4)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 2), (4, 2), (5, 2), (3, 3), (6, 2),
   (4, 3), (3, 4), (5, 3), (14, 2), (6, 3),
   (3, 5), (4, 4), (5, 4), (3, 6), (4, 5),
   (6, 4), (3, 7), (14, 3), (5, 5), (4, 6),
   (3, 8), (6, 5), (5, 6), (4, 7), (3, 9),
   (14, 4), (6, 6), (3, 10), (4, 8), (5, 7),
   (3, 11), (4, 9), (6, 7), (5, 8), (3, 12),
   (14, 5), (4, 10), (3, 13), (6, 8), (5, 9),
   (4, 11), (3, 14), (14, 6), (5, 10), (6, 9),
   (3, 15)]

theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide

theorem D₀_nonempty : D₀.Nonempty := by decide

theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ 16 := by decide

theorem bound_Y : ∀ p, p.1 ∈ D₀ → 2 ≤ p.2 → labelWeight p < Y → p.2 < 16 := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ 16 ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)
  have := pow_ge p.1 h1
  unfold labelWeight at h3
  omega

theorem labelsBelow_Y : labelsBelow D₀ 2 Y =
    (D₀ ×ˢ Finset.range 16).filter (fun p ↦ 2 ≤ p.2 ∧ labelWeight p < Y) :=
  labelsBelow_eq_of_range bound_Y (by decide)

theorem labelsBelow_eq : labelsBelow D₀ 2 Y = lsAll.toFinset := by
  rw [labelsBelow_Y]; decide

theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ 2 Y := by
  rw [labelsBelow_eq]; decide

theorem lsU_nodup : lsU.Nodup := by decide

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 995 + 299 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     2058, 286, 294, 191, 221, 229, 305, 233, 552, 2059, 287, 222,
     230, 299, 234, 549, 241, 553, 2061, 326, 223, 231, 301, 235,
     312, 584, 561, 2069, 327, 302, 331, 309, 237, 313, 248, 1064,
     2074, 2082, 303, 238, 314, 245, 352, 249, 568, 2075, 334, 311,
     239, 315, 250, 353, 1096, 569, 2077, 335, 389, 247, 317, 251,
     570, 600, 608, 390]
  , [     343, 318, 347, 355, 253, 360, 601, 609, 391, 2091, 319, 254,
     357, 602, 361, 2118, 1081, 2122, 350, 358, 255, 362, 416, 369,
     1112, 616, 398, 351, 359, 1102, 363, 417, 613, 1113, 617, 399,
     2106, 410, 418, 365, 1114, 376, 672, 625, 407, 2107, 366, 419,
     373, 424, 377, 673, 1128, 2138, 2109, 367, 421, 378, 425, 621,
     2135, 632, 414, 422]
  , [     375, 426, 379, 433, 629, 680, 633, 415, 423, 453, 427, 381,
     677, 634, 681, 2150, 454, 2154, 382, 429, 465, 440, 635, 689,
     1144, 455, 430, 383, 437, 709, 441, 637, 1192, 1145, 2210, 431,
     461, 442, 472, 480, 721, 696, 2158, 462, 439, 469, 443, 473,
     481, 800, 697, 2159, 463, 782, 474, 445, 717, 698, 728, 736,
     2167, 471, 446, 475]
  , [     483, 725, 488, 729, 737, 2245, 2219, 447, 477, 485, 730, 489,
     808, 1209, 2174, 478, 486, 727, 490, 731, 497, 809, 744, 2175,
     479, 487, 806, 491, 733, 741, 817, 745, 1568, 2234, 799, 734,
     493, 811, 504, 1320, 753, 1569, 2235, 494, 735, 501, 813, 505,
     824, 1256, 2266, 2237, 495, 814, 506, 821, 749, 825, 760, 1576,
     2275, 503, 815, 507]
  , [     826, 757, 864, 761, 1577, 2277, 846, 823, 509, 827, 762, 865,
     1608, 1585, 2282, 510, 901, 759, 829, 763, 1337, 1272, 2349, 902,
     511, 830, 859, 867, 765, 872, 1273, 1592, 903, 1358, 831, 766,
     869, 1274, 873, 2286, 1593, 2293, 862, 870, 767, 874, 928, 881,
     1624, 1632, 910, 863, 871, 1371, 875, 929, 1384, 1625, 1633, 911,
     2618, 922, 930, 877]
  , [     1626, 888, 2395, 2403, 919, 1374, 878, 931, 885, 936, 889, 2302,
     1640, 1422, 1375, 879, 933, 890, 937, 1637, 2303, 1641, 926, 934,
     887, 938, 891, 945, 1400, 1696, 1649, 927, 935, 965, 939, 893,
     1448, 1401, 1697, 2413, 966, 2424, 894, 941, 977, 952, 1645, 2467,
     1656, 967, 942, 895, 949, 1403, 953, 1653, 1704, 1657, 1439, 943,
     973, 954, 984, 992]
  , [     1658, 1705, 2427, 974, 951, 981, 955, 985, 993, 1659, 1713, 2429,
     975, 1454, 986, 957, 1733, 1465, 1661, 2477, 2513, 983, 958, 987,
     995, 1496, 1000, 1745, 1720, 2757, 1486, 959, 989, 997, 1497, 1001,
     1824, 1721, 2520, 990, 998, 1498, 1002, 1741, 1009, 1752, 1760, 2521,
     991, 999, 1499, 1003, 1749, 1512, 1753, 1761, 2765, 2746, 1471, 1501,
     1005, 1754, 1016, 1832]
  , [     2531, 2773, 1502, 1006, 1751, 1013, 1755, 1017, 1833, 1768, 2778, 1503,
     1007, 1830, 1018, 1757, 1765, 1841, 1769, 2779, 2545, 1015, 1758, 1019,
     1835, 1528, 2854, 1777, 2781, 2789, 1518, 1759, 1021, 1837, 1529, 1848,
     2541, 2859, 2552, 1022, 1838, 1530, 1845, 1773, 1849, 1784, 2861, 2553,
     1023, 1839, 1531, 1850, 1781, 1888, 1785, 2869, 2797, 1870, 1847, 1533,
     1851, 1786, 1889, 2555]
  , [     2874, 2805, 1534, 1925, 1783, 1853, 1787, 2871, 2557, 2875, 1926, 1535,
     1854, 1883, 1891, 1789, 1896, 2807, 2877, 1927, 3385, 1855, 1790, 1893,
     2559, 1897, 2907, 2915, 2813, 1886, 1894, 1791, 1898, 1952, 1905, 2814,
     2917, 1934, 1887, 1895, 3641, 1899, 1953, 2918, 2815, 2922, 1935, 2929,
     1946, 1954, 1901, 2911, 1912, 3419, 2923, 1943, 3432, 1902, 1955, 1909,
     1960, 1913, 2978, 2925]
  , [     3674, 2936, 1903, 1957, 1914, 1961, 2926, 2979, 2933, 1950, 1958, 1911,
     1962, 1915, 1969, 2927, 2981, 2938, 1951, 1959, 1989, 1963, 1917, 2982,
     2935, 2986, 2939, 1990, 3448, 1918, 1965, 2001, 1976, 3013, 2987, 2941,
     1991, 1966, 1919, 1973, 3014, 1977, 2942, 2989, 3025, 3000, 1967, 1997,
     1978, 2008, 2016, 2943, 2997, 3451, 1998, 1975, 2005, 1979, 2009, 2017,
     3021, 3002, 3032, 1999]
  , [     3706, 2010, 1981, 3022, 2999, 3029, 3003, 3033, 2007, 1982, 2011, 2019,
     3023, 2024, 3034, 3005, 3781, 3513, 1983, 2013, 2021, 3031, 2025, 3035,
     3043, 3544, 2014, 2022, 3768, 2026, 3534, 2033, 3037, 3045, 3545, 2015,
     2023, 3769, 2027, 3038, 3046, 3546, 3050, 3789, 3057, 3800, 3808, 2029,
     3039, 2040, 3547, 3051, 3797, 3560, 2030, 3809, 2037]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 697,
    maskSum lsU (getMask i) = i + 299 := by decide

theorem M_ok : ∀ i ∈ Finset.range 697,
    maskSum lsU (getMask i) = i + 299 := by
  intro i hi
  have hi' : i < 697 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 299 ≤ n → n ≤ 995 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 299), ?_⟩
  have h := M_ok (n - 299) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 299 ≤ n → n + 299 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 2 Y \ lsU.toFinset, labelWeight p + 2 * 299 ≤
    (∑ q ∈ (labelsBelow D₀ 2 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 299 ≤ (∑ q ∈ labelsBelow D₀ 2 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 2`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 2 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (299 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 2 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 2) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

/-- A concrete instance: `D = {3, 4, 5, 6, 14}`. -/
def D₁ : Finset ℕ := {3, 4, 5, 6, 14}

theorem sigma_D₁ : ∑ d ∈ D₁, (d - 1 : ℚ)⁻¹ = 1061 / 780 := by
  unfold D₁; norm_num

theorem B_D₁ : ∑ d ∈ D₁, (d ^ 2 : ℚ) * (d - 1 : ℚ)⁻¹ = 29921 / 780 := by
  unfold D₁; norm_num

theorem erdos124_D₁ : ∀ᶠ n in atTop, n ∈ ∑ d ∈ D₁, sumsOfDistinctPowers d 2 := by
  refine erdos124_of_contains (D := D₁) (by decide) (by decide) ?_ ?_
  · rw [sigma_D₁]; norm_num
  · rw [B_D₁, sigma_D₁]; norm_num

end Erdos124.Paper.Base345614K2
