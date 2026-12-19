import Erdos124.Paper.Sec27_Families
import Erdos124.Paper.Sec27_Criterion

/-!
# Section 27, class J: Erdős 124 with cutoff `k = 2` for two classes of tuples

This file proves the `k = 2` case of Erdős 124 for **two** infinite classes of tuples, by
instantiating the seed-plus-margin criterion
`Erdos124.Paper.Criterion.eventually_of_seed_family_capacity` (which is valid for every cutoff
`k`):

| `D₀` | `k` | `Y` | `E` | `W₀` | `J` |
| --- | --- | --- | --- | --- | --- |
| `{3, 4, 5, 6}` | `2` | `1296` | `1069` | `7625` | `9` |
| `{3, 4, 5, 6, 7}` | `2` | `343` | `313` | `1459` | `7` |

In both cases the seed cap cover (`[E, C₀ − E]` inside the subset sums of the labels below `Y`) is
certified by a table of bitmask witnesses, exactly as in `Erdos124.Paper` (family `{3,4,6,7}`).
The finite margin obligation on `[Y, W₀)` is discharged by one `decide` over the explicit list of
check points, after truncating the exponent range to `J`.

Everything below is fully proved; the two exported theorems depend only on the three standard
Lean axioms `propext`, `Classical.choice` and `Quot.sound`.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.ClassJ

open Erdos124
open Erdos124.Paper

/-! ## Generic helpers (valid for any cutoff `k`) -/

/-- The label row of `D₀` below `M`, with the exponent range truncated to `< J`. -/
def truncRowK (D₀ : Finset ℕ) (k J M : ℕ) : Finset (ℕ × ℕ) :=
  (D₀ ×ˢ Finset.range J).filter (fun p ↦ k ≤ p.2 ∧ labelWeight p < M)

/-- If every label of weight below `W₀` has exponent below `J`, then for every `M ∈ [Y, W₀]` the
label row below `M` is the truncated row `truncRowK D₀ k J M`. -/
theorem labelsBelow_truncK {D₀ : Finset ℕ} {k J Y W₀ : ℕ}
    (hbound : ∀ p, p.1 ∈ D₀ → k ≤ p.2 → labelWeight p < W₀ → p.2 < J)
    (hJY : J ≤ Y + 1) (M : ℕ) (hM₁ : Y ≤ M) (hM : M ≤ W₀) :
    labelsBelow D₀ k M = truncRowK D₀ k J M := by
  unfold truncRowK
  exact labelsBelow_eq_of_range (fun p h1 h2 h3 ↦ hbound p h1 h2 (by omega)) (by omega)

/-- Exponent bound from a lower bound on the `J`-th powers. -/
theorem bound_of_powK {D₀ : Finset ℕ} {k J W₀ : ℕ} (hD₀ : ∀ d ∈ D₀, 2 ≤ d)
    (hpow : ∀ d ∈ D₀, W₀ ≤ d ^ J) :
    ∀ p, p.1 ∈ D₀ → k ≤ p.2 → labelWeight p < W₀ → p.2 < J := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ J ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := hD₀ p.1 h1; omega) (by omega)
  have := hpow p.1 h1
  unfold labelWeight at h3
  omega

/-- The finite margin obligation `hfin`, from the truncated rows. -/
theorem hfin_of_truncK {D₀ : Finset ℕ} {k J Y W₀ E : ℕ} {L : List ℕ}
    (hbound : ∀ p, p.1 ∈ D₀ → k ≤ p.2 → labelWeight p < W₀ → p.2 < J)
    (hJY : J ≤ Y + 1) (hYW : Y ≤ W₀)
    (hweights : ∀ q ∈ truncRowK D₀ k J W₀, Y ≤ labelWeight q → labelWeight q ∈ L)
    (hmargin : ∀ w ∈ L, Y ≤ w ∧ w ≤ W₀ ∧
      w + 2 * E ≤ (∑ q ∈ truncRowK D₀ k J w, labelWeight q) + 1)
    (hYL : Y ∈ L) (hWL : W₀ - 1 ∈ L) :
    ∀ w : ℕ, Y ≤ w → w < W₀ →
      (w = Y ∨ w + 1 = W₀ ∨ ∃ q ∈ labelsBelow D₀ k W₀, labelWeight q = w) →
      w + 2 * E ≤ (∑ q ∈ labelsBelow D₀ k w, labelWeight q) + 1 := by
  intro w hw₁ hw₂ hjump
  have key : ∀ u : ℕ, Y ≤ u → u ≤ W₀ → u ∈ L →
      u + 2 * E ≤ (∑ q ∈ labelsBelow D₀ k u, labelWeight q) + 1 := by
    intro u hu₁ hu₂ huL
    rw [labelsBelow_truncK hbound hJY u hu₁ hu₂]
    exact (hmargin u huL).2.2
  have hwL : w ∈ L := by
    rcases hjump with hwY | hw | ⟨q, hq, hqw⟩
    · rw [hwY]; exact hYL
    · have hw' : w = W₀ - 1 := by omega
      rw [hw']; exact hWL
    · have hq' : q ∈ truncRowK D₀ k J W₀ := by
        rw [← labelsBelow_truncK hbound hJY W₀ hYW le_rfl]
        exact hq
      have := hweights q hq' (by omega)
      rwa [hqw] at this
  exact key w hw₁ (le_of_lt hw₂) hwL

/-- **The generic driver.**  All the numeric data of a class is collected here. -/
theorem erdos124_of_seed_dataK {D₀ D : Finset ℕ} {k J Y W₀ E C : ℕ} {L : List ℕ}
    (hD : ∀ d ∈ D, 2 ≤ d) (hD₀ : ∀ d ∈ D₀, 2 ≤ d) (hsub : D₀ ⊆ D) (hne : D₀.Nonempty)
    (hbound : ∀ p, p.1 ∈ D₀ → k ≤ p.2 → labelWeight p < W₀ → p.2 < J)
    (hJY : J ≤ Y + 1) (hYW : Y ≤ W₀) (hW₁ : 1 ≤ W₀)
    (hσ : 1 < ∑ d ∈ D₀, (d - 1 : ℚ)⁻¹)
    (hW₀ : (∑ d ∈ D₀, (d ^ k : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (E : ℚ) - 1 ≤
      (W₀ : ℚ) * ((∑ d ∈ D₀, (d - 1 : ℚ)⁻¹) - 1))
    (hseed : ∀ n, E ≤ n → n + E ≤ ∑ q ∈ labelsBelow D₀ k Y, labelWeight q →
      ∃ u ⊆ labelsBelow D₀ k Y, ∑ q ∈ u, labelWeight q = n)
    (hC : ∑ q ∈ labelsBelow D₀ k Y, labelWeight q = C) (hEC : E ≤ C) (hgapC : Y + 2 * E ≤ C + 2)
    (hweights : ∀ q ∈ truncRowK D₀ k J W₀, Y ≤ labelWeight q → labelWeight q ∈ L)
    (hmargin : ∀ w ∈ L, Y ≤ w ∧ w ≤ W₀ ∧
      w + 2 * E ≤ (∑ q ∈ truncRowK D₀ k J w, labelWeight q) + 1)
    (hYL : Y ∈ L) (hWL : W₀ - 1 ∈ L) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k := by
  refine Erdos124.Paper.Criterion.eventually_of_seed_family_capacity
    hD hD₀ hsub hne k E Y W₀ ?_ hseed ?_ hσ hW₁ hW₀ ?_
  · rw [hC]; exact hEC
  · rw [hC]; exact hgapC
  · exact hfin_of_truncK hbound hJY hYW hweights hmargin hYL hWL


/-! ## Class 1: `D₀ = {3, 4, 5, 6}`, `k = 2`, `Y = 1296`, `E = 1069`, `W₀ = 7625`, `J = 9` -/

def DJ3456 : Finset ℕ := {3, 4, 5, 6}

def ptsJ3456 : List ℕ := [1296, 2187, 3125, 4096, 6561, 7624]

theorem DJ3456_ge : ∀ d ∈ DJ3456, 2 ≤ d := by decide

theorem DJ3456_nonempty : DJ3456.Nonempty := by decide

theorem sigma_J3456 : ∑ d ∈ DJ3456, (d - 1 : ℚ)⁻¹ = 77 / 60 := by
  unfold DJ3456; norm_num

theorem B_J3456 : ∑ d ∈ DJ3456, (d ^ 2 : ℚ) * (d - 1 : ℚ)⁻¹ = 1397 / 60 := by
  unfold DJ3456; norm_num

theorem bound_J3456 : ∀ p, p.1 ∈ DJ3456 → 2 ≤ p.2 → labelWeight p < 7625 → p.2 < 9 :=
  bound_of_powK DJ3456_ge (by decide)

/-- The seed labels below the cap `1296` (the order matters for the bitmask table). -/
def famJ3456Labels : List (ℕ × ℕ) :=
  [(3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (4, 2), (4, 3),
   (4, 4), (4, 5), (5, 2), (5, 3), (5, 4), (6, 2), (6, 3)]

theorem famJ3456Labels_nodup : famJ3456Labels.Nodup := by decide

theorem labelsBelow_DJ3456_1296 : labelsBelow DJ3456 2 1296 = famJ3456Labels.toFinset := by
  rw [labelsBelow_truncK (Y := 1296) bound_J3456 (by decide) 1296 (by decide) (by decide)]
  decide

theorem famJ3456_C : ∑ q ∈ famJ3456Labels.toFinset, labelWeight q = 3476 := by decide

theorem cap_J3456 : ∑ q ∈ labelsBelow DJ3456 2 1296, labelWeight q = 3476 := by
  rw [labelsBelow_DJ3456_1296]; exact famJ3456_C

def famJ3456M0 : List ℕ :=
  [60, 601, 4785, 91, 3176, 241, 149, 210, 632, 61,
   122, 30, 2670, 180, 721, 3146, 211, 633, 541, 123,
   31, 752, 181, 242, 150, 572, 3297, 62, 321, 3688,
   753, 661, 243, 151, 573, 352, 63, 1049, 692, 3597,
   182, 723, 3808, 3237, 353, 261, 322, 693, 92, 183,
   1169, 3809, 292, 833, 3207, 323, 3690, 93, 663, 3748,
   864, 212, 354, 262]

def famJ3456M1 : List ℕ :=
  [124, 694, 1201, 4757, 1170, 865, 213, 355, 263, 125,
   695, 94, 4278, 244, 1593, 294, 835, 4357, 605, 4789,
   95, 3180, 245, 866, 214, 636, 7303, 126, 1112, 1203,
   3181, 725, 867, 215, 637, 4358, 127, 1113, 756, 3661,
   246, 1232, 4309, 1282, 1144, 325, 3692, 757, 3182, 247,
   1233, 4390, 356, 1145, 1053, 1114, 4191, 1264, 727, 1314,
   4310, 357, 1625, 326]

def famJ3456M2 : List ℕ :=
  [1115, 758, 1265, 1173, 1234, 1656, 837, 1146, 327, 3694,
   759, 1745, 4342, 868, 1657, 358, 1147, 1055, 1776, 1205,
   1266, 1174, 869, 13937, 359, 1345, 5149, 1777, 1685, 1267,
   1175, 152, 1376, 839, 2282, 1716, 5211, 1206, 1747, 5269,
   153, 1377, 1285, 1346, 1717, 1116, 1207, 184, 10348, 871,
   1857, 2222, 1347, 5151, 1117, 1687, 185, 1888, 154, 1378,
   1286, 1148, 1718, 5873]

def famJ3456M3 : List ℕ :=
  [5781, 665, 1889, 155, 1379, 1287, 264, 1719, 696, 5302,
   186, 10350, 1318, 1859, 5381, 265, 5813, 697, 5303, 187,
   1890, 1238, 296, 6318, 1150, 8793, 5213, 5783, 385, 1891,
   1239, 216, 5382, 266, 5814, 416, 10862, 1270, 3753, 4251,
   217, 5383, 267, 5815, 417, 8944, 386, 248, 156, 298,
   11489, 2286, 3272, 897, 8945, 387, 249, 157, 218, 8544,
   928, 3273, 418, 11789]

def famJ3456M4 : List ℕ :=
  [188, 729, 5335, 219, 3304, 929, 328, 419, 760, 189,
   250, 158, 1382, 3305, 3213, 329, 899, 761, 669, 251,
   159, 1383, 360, 268, 3275, 700, 9393, 190, 449, 2064,
   1863, 361, 269, 330, 701, 480, 191, 1177, 2065, 300,
   841, 3215, 331, 4515, 481, 389, 450, 872, 220, 362,
   270, 4425, 420, 961, 2097, 451, 873, 221, 363, 271,
   992, 421, 482, 390]

def famJ3456M5 : List ℕ :=
  [252, 2067, 302, 843, 4365, 993, 901, 483, 391, 253,
   874, 222, 1289, 932, 1721, 422, 963, 2099, 733, 875,
   223, 3308, 933, 332, 423, 764, 2579, 254, 1240, 2128,
   1290, 4367, 333, 903, 765, 4486, 255, 1241, 2129, 364,
   934, 1441, 2611, 1410, 1272, 453, 1322, 4318, 365, 935,
   334, 4518, 484, 1273, 1181, 1242, 2130, 845, 5029, 335,
   4519, 485, 1753, 454]

def famJ3456M6 : List ℕ :=
  [876, 2131, 366, 1352, 1443, 1784, 965, 1274, 455, 877,
   6225, 367, 1353, 996, 1785, 486, 1275, 1183, 2071, 1384,
   847, 5031, 997, 2612, 487, 1473, 2643, 878, 1385, 1293,
   1354, 1725, 1504, 967, 2103, 3089, 879, 1865, 4462, 1355,
   998, 1505, 1413, 1474, 1896, 1244, 1386, 1294, 5449, 999,
   1985, 3121, 1475, 1897, 1245, 1387, 1295, 2016, 1445, 1506,
   1414, 1276, 2164, 1326]

def famJ3456M7 : List ℕ :=
  [1867, 5389, 2017, 1925, 1507, 1415, 392, 1898, 1246, 2134,
   1956, 5451, 1446, 1987, 3123, 393, 1899, 1247, 2135, 1957,
   1356, 1447, 424, 2676, 1278, 2166, 3152, 5483, 5391, 1357,
   1927, 425, 2677, 394, 2167, 3153, 1388, 1958, 6113, 3635,
   905, 5511, 395, 2647, 5342, 1389, 1959, 936, 5542, 426,
   2678, 3185, 3093, 3154, 1869, 6053, 937, 5543, 427, 2679,
   1478, 1900, 3155, 1390]

def famJ3456M8 : List ℕ :=
  [9033, 5453, 6023, 907, 3125, 1479, 456, 7249, 1391, 6054,
   938, 7731, 1510, 3605, 3187, 457, 2072, 1871, 6055, 939,
   3636, 1511, 488, 396, 1902, 2073, 5965, 9035, 5033, 2192,
   1991, 489, 397, 458, 7251, 5486, 9481, 2022, 2193, 428,
   969, 2105, 459, 2074, 5487, 2224, 2023, 1000, 429, 490,
   398, 4553, 2075, 5967, 2225, 5035, 1001, 909, 491, 399,
   5998, 6169, 10321, 2705]

def famJ3456M9 : List ℕ :=
  [940, 2195, 430, 971, 2107, 4554, 2736, 12510, 2226, 941,
   1002, 431, 1417, 2305, 4555, 2737, 2136, 2227, 6119, 1003,
   911, 4586, 3190, 460, 6171, 2137, 2707, 942, 1449, 2256,
   1418, 2306, 461, 2076, 14417, 6801, 943, 1929, 2257, 492,
   2307, 2169, 2077, 2138, 1960, 2288, 1450, 2338, 493, 2108,
   462, 6833, 2139, 1961, 2289, 1451, 2258, 973, 2109, 463,
   2078, 6233, 2228, 2769]

def famJ3456M10 : List ℕ :=
  [1004, 2259, 494, 1480, 2171, 2079, 2800, 1962, 2290, 1005,
   2620, 495, 1481, 2369, 6173, 2801, 1963, 2291, 2199, 1512,
   975, 2111, 3097, 2740, 6235, 2230, 2771, 1006, 1513, 1421,
   1482, 2370, 2741, 2140, 2231, 3217, 1007, 1993, 2881, 1483,
   2371, 6175, 2141, 2711, 272, 1453, 1514, 1422, 2310, 2172,
   2742, 3249, 6059, 273, 1933, 1515, 1423, 2311, 2173, 2743,
   304, 1964, 2292, 1454]

def famJ3456M11 : List ℕ :=
  [1995, 2883, 5578, 2653, 6837, 305, 1965, 274, 1455, 2262,
   2684, 5579, 2174, 3160, 785, 6807, 275, 1935, 2263, 2685,
   1484, 816, 3161, 306, 1966, 2294, 3280, 5611, 3330, 1485,
   817, 6839, 307, 1967, 2295, 3281, 1516, 2404, 3193, 3101,
   3162, 787, 3312, 2775, 336, 1517, 2405, 1486, 818, 3163,
   2806, 3313, 3221, 337, 1997, 2885, 1487, 819, 7257, 2807,
   368, 276, 2916, 1518]

def famJ3456M12 : List ℕ :=
  [2406, 3195, 3103, 3824, 3253, 369, 277, 338, 1519, 2407,
   3393, 7197, 3825, 308, 849, 3223, 339, 1999, 2887, 5582,
   3764, 880, 309, 370, 278, 2201, 3425, 3333, 3394, 3765,
   881, 789, 371, 279, 2919, 3905, 6502, 3395, 820, 3165,
   310, 851, 3936, 2202, 3426, 3334, 3196, 821, 882, 311,
   1297, 3937, 2203, 3427, 3335, 2312, 3767, 883, 791, 2234,
   4374, 340, 3907, 7429]

def famJ3456M13 : List ℕ :=
  [2313, 822, 1329, 4885, 1298, 3938, 341, 2344, 8685, 3198,
   823, 1809, 4406, 372, 3939, 3287, 2264, 7430, 1840, 4917,
   1330, 4407, 373, 8033, 342, 2265, 7431, 1841, 7863, 1331,
   4887, 853, 2296, 343, 2346, 8687, 6409, 4918, 884, 10993,
   374, 1360, 2205, 2266, 9167, 1842, 4919, 885, 14427, 375,
   1361, 7383, 2267, 9613, 1843, 2376, 2467, 1392, 855, 2298,
   2206, 3430, 11073, 5937]

def famJ3456M14 : List ℕ :=
  [2377, 886, 1393, 1301, 1362, 2207, 3431, 2408, 2316, 10364,
   887, 1873, 2238, 1363, 6301, 3911, 2409, 2317, 1904, 1333,
   1394, 1302, 3225, 9646, 2348, 2889, 5939, 1905, 1813, 1395,
   1303, 280, 2920, 2268, 2410, 1844, 6473, 1334, 1875, 5397,
   281, 2921, 2269, 2411, 400, 1906, 1335, 312, 2438, 2300,
   11472, 2350, 2891, 401, 1907, 1815, 313, 2439, 282, 2922,
   432, 3337, 1846, 3769]

def famJ3456M15 : List ℕ :=
  [2470, 793, 5399, 283, 2923, 433, 6506, 402, 824, 2471,
   314, 11505, 2302, 3288, 913, 3338, 403, 825, 2951, 315,
   6534, 944, 3289, 434, 2412, 2982, 3489, 5911, 795, 3320,
   945, 344, 435, 2413, 2983, 826, 6566, 1398, 3321, 3229,
   345, 915, 2893, 4498, 464, 6567, 1399, 376, 284, 2924,
   5009, 2414, 3400, 465, 3832, 1879, 377, 285, 346, 4530,
   496, 404, 1910, 3833]

def famJ3456M16 : List ℕ :=
  [316, 857, 3231, 347, 3432, 497, 405, 466, 888, 317,
   378, 286, 2926, 436, 977, 3402, 467, 889, 797, 379,
   287, 1008, 437, 498, 406, 828, 3553, 318, 859, 3944,
   1009, 917, 499, 407, 829, 890, 319, 1305, 948, 3293,
   438, 979, 4064, 3493, 891, 799, 3324, 949, 348, 439,
   1425, 4065, 830, 1337, 3463, 1306, 3946, 349, 919, 4004,
   4502, 468, 1817, 4414]

def famJ3456M17 : List ℕ :=
  [380, 950, 1457, 5013, 1426, 1848, 469, 1338, 4415, 381,
   951, 350, 4534, 500, 1849, 3975, 1339, 4895, 861, 5045,
   351, 3436, 501, 8161, 470, 892, 7559, 382, 1368, 1459,
   3437, 981, 1850, 471, 893, 10065, 383, 1369, 1012, 3917,
   502, 1488, 4565, 2475, 1400, 863, 3948, 1013, 3438, 503,
   1489, 8071, 894, 1401, 1309, 1370, 4447, 1520, 983, 2986,
   4566, 895, 1881, 4478]

def famJ3456M18 : List ℕ :=
  [1371, 1014, 1521, 1429, 1490, 1912, 1341, 1402, 1310, 3950,
   1015, 2001, 4598, 1491, 1913, 1821, 1403, 1311, 2032, 1461,
   1522, 1430, 1852, 11961, 1342, 1883, 5405, 2033, 1941, 1523,
   1431, 408, 1914, 1343, 2538, 1972, 5467, 1462, 2003, 5525,
   409, 1915, 1823, 2539, 1973, 1372, 1463, 440, 10604, 1854,
   6009, 2478, 3019, 5407, 1373, 1943, 441, 5526, 410, 3050,
   2479, 1404, 1974, 6129]

def famJ3456M19 : List ℕ :=
  [6037, 921, 5527, 411, 3051, 2959, 1405, 1975, 952, 5558,
   442, 10606, 2990, 3497, 5919, 1885, 6069, 953, 5559, 443,
   8688, 1494, 1916, 6574, 1406, 9049, 5469, 6039, 923, 4008,
   1495, 472, 6575, 1407, 6070, 954, 11118, 1526, 4009, 4507,
   473, 7055, 1887, 6071, 955, 9200, 1527, 504, 412, 1918,
   11745, 2542, 3528, 5049, 9201, 2007, 505, 413, 474, 9082,
   2543, 3529, 2038, 11485]

def famJ3456M20 : List ℕ :=
  [444, 985, 5591, 475, 3560, 3023, 11516, 2039, 1016, 445,
   506, 414, 3054, 3561, 3469, 3530, 5051, 1017, 925, 507,
   415, 3055, 4041, 6638, 3531, 956, 9649, 446, 987, 2320,
   3501, 3562, 3470, 7625, 957, 1018, 447, 1433, 2321, 3981,
   3563, 3471, 9053, 6135, 1019, 927, 4012, 4510, 476, 4043,
   7565, 7626, 958, 1465, 2353, 1434, 2322, 477, 8137]

theorem famJ3456M0_ok : ∀ i ∈ Finset.range 64,
    maskSum famJ3456Labels (lgetD famJ3456M0 i) = i + 1069 := by decide

theorem famJ3456M1_ok : ∀ i ∈ Finset.range 64,
    maskSum famJ3456Labels (lgetD famJ3456M1 i) = i + 1133 := by decide

theorem famJ3456M2_ok : ∀ i ∈ Finset.range 64,
    maskSum famJ3456Labels (lgetD famJ3456M2 i) = i + 1197 := by decide

theorem famJ3456M3_ok : ∀ i ∈ Finset.range 64,
    maskSum famJ3456Labels (lgetD famJ3456M3 i) = i + 1261 := by decide

theorem famJ3456M4_ok : ∀ i ∈ Finset.range 64,
    maskSum famJ3456Labels (lgetD famJ3456M4 i) = i + 1325 := by decide

theorem famJ3456M5_ok : ∀ i ∈ Finset.range 64,
    maskSum famJ3456Labels (lgetD famJ3456M5 i) = i + 1389 := by decide

theorem famJ3456M6_ok : ∀ i ∈ Finset.range 64,
    maskSum famJ3456Labels (lgetD famJ3456M6 i) = i + 1453 := by decide

theorem famJ3456M7_ok : ∀ i ∈ Finset.range 64,
    maskSum famJ3456Labels (lgetD famJ3456M7 i) = i + 1517 := by decide

theorem famJ3456M8_ok : ∀ i ∈ Finset.range 64,
    maskSum famJ3456Labels (lgetD famJ3456M8 i) = i + 1581 := by decide

theorem famJ3456M9_ok : ∀ i ∈ Finset.range 64,
    maskSum famJ3456Labels (lgetD famJ3456M9 i) = i + 1645 := by decide

theorem famJ3456M10_ok : ∀ i ∈ Finset.range 64,
    maskSum famJ3456Labels (lgetD famJ3456M10 i) = i + 1709 := by decide

theorem famJ3456M11_ok : ∀ i ∈ Finset.range 64,
    maskSum famJ3456Labels (lgetD famJ3456M11 i) = i + 1773 := by decide

theorem famJ3456M12_ok : ∀ i ∈ Finset.range 64,
    maskSum famJ3456Labels (lgetD famJ3456M12 i) = i + 1837 := by decide

theorem famJ3456M13_ok : ∀ i ∈ Finset.range 64,
    maskSum famJ3456Labels (lgetD famJ3456M13 i) = i + 1901 := by decide

theorem famJ3456M14_ok : ∀ i ∈ Finset.range 64,
    maskSum famJ3456Labels (lgetD famJ3456M14 i) = i + 1965 := by decide

theorem famJ3456M15_ok : ∀ i ∈ Finset.range 64,
    maskSum famJ3456Labels (lgetD famJ3456M15 i) = i + 2029 := by decide

theorem famJ3456M16_ok : ∀ i ∈ Finset.range 64,
    maskSum famJ3456Labels (lgetD famJ3456M16 i) = i + 2093 := by decide

theorem famJ3456M17_ok : ∀ i ∈ Finset.range 64,
    maskSum famJ3456Labels (lgetD famJ3456M17 i) = i + 2157 := by decide

theorem famJ3456M18_ok : ∀ i ∈ Finset.range 64,
    maskSum famJ3456Labels (lgetD famJ3456M18 i) = i + 2221 := by decide

theorem famJ3456M19_ok : ∀ i ∈ Finset.range 64,
    maskSum famJ3456Labels (lgetD famJ3456M19 i) = i + 2285 := by decide

theorem famJ3456M20_ok : ∀ i ∈ Finset.range 59,
    maskSum famJ3456Labels (lgetD famJ3456M20 i) = i + 2349 := by decide

theorem famJ3456_table : ∀ n, 1069 ≤ n → n ≤ 2407 → ∃ m, maskSum famJ3456Labels m = n := by
  intro n h1 h2
  by_cases c0 : n < 1133
  · refine ⟨lgetD famJ3456M0 (n - 1069), ?_⟩
    have h := famJ3456M0_ok (n - 1069) (Finset.mem_range.mpr (by omega))
    omega
  ·
    by_cases c1 : n < 1197
    · refine ⟨lgetD famJ3456M1 (n - 1133), ?_⟩
      have h := famJ3456M1_ok (n - 1133) (Finset.mem_range.mpr (by omega))
      omega
    ·
      by_cases c2 : n < 1261
      · refine ⟨lgetD famJ3456M2 (n - 1197), ?_⟩
        have h := famJ3456M2_ok (n - 1197) (Finset.mem_range.mpr (by omega))
        omega
      ·
        by_cases c3 : n < 1325
        · refine ⟨lgetD famJ3456M3 (n - 1261), ?_⟩
          have h := famJ3456M3_ok (n - 1261) (Finset.mem_range.mpr (by omega))
          omega
        ·
          by_cases c4 : n < 1389
          · refine ⟨lgetD famJ3456M4 (n - 1325), ?_⟩
            have h := famJ3456M4_ok (n - 1325) (Finset.mem_range.mpr (by omega))
            omega
          ·
            by_cases c5 : n < 1453
            · refine ⟨lgetD famJ3456M5 (n - 1389), ?_⟩
              have h := famJ3456M5_ok (n - 1389) (Finset.mem_range.mpr (by omega))
              omega
            ·
              by_cases c6 : n < 1517
              · refine ⟨lgetD famJ3456M6 (n - 1453), ?_⟩
                have h := famJ3456M6_ok (n - 1453) (Finset.mem_range.mpr (by omega))
                omega
              ·
                by_cases c7 : n < 1581
                · refine ⟨lgetD famJ3456M7 (n - 1517), ?_⟩
                  have h := famJ3456M7_ok (n - 1517) (Finset.mem_range.mpr (by omega))
                  omega
                ·
                  by_cases c8 : n < 1645
                  · refine ⟨lgetD famJ3456M8 (n - 1581), ?_⟩
                    have h := famJ3456M8_ok (n - 1581) (Finset.mem_range.mpr (by omega))
                    omega
                  ·
                    by_cases c9 : n < 1709
                    · refine ⟨lgetD famJ3456M9 (n - 1645), ?_⟩
                      have h := famJ3456M9_ok (n - 1645) (Finset.mem_range.mpr (by omega))
                      omega
                    ·
                      by_cases c10 : n < 1773
                      · refine ⟨lgetD famJ3456M10 (n - 1709), ?_⟩
                        have h := famJ3456M10_ok (n - 1709) (Finset.mem_range.mpr (by omega))
                        omega
                      ·
                        by_cases c11 : n < 1837
                        · refine ⟨lgetD famJ3456M11 (n - 1773), ?_⟩
                          have h := famJ3456M11_ok (n - 1773) (Finset.mem_range.mpr (by omega))
                          omega
                        ·
                          by_cases c12 : n < 1901
                          · refine ⟨lgetD famJ3456M12 (n - 1837), ?_⟩
                            have h := famJ3456M12_ok (n - 1837) (Finset.mem_range.mpr (by omega))
                            omega
                          ·
                            by_cases c13 : n < 1965
                            · refine ⟨lgetD famJ3456M13 (n - 1901), ?_⟩
                              have h := famJ3456M13_ok (n - 1901) (Finset.mem_range.mpr (by omega))
                              omega
                            ·
                              by_cases c14 : n < 2029
                              · refine ⟨lgetD famJ3456M14 (n - 1965), ?_⟩
                                have h := famJ3456M14_ok (n - 1965) (Finset.mem_range.mpr (by omega))
                                omega
                              ·
                                by_cases c15 : n < 2093
                                · refine ⟨lgetD famJ3456M15 (n - 2029), ?_⟩
                                  have h := famJ3456M15_ok (n - 2029) (Finset.mem_range.mpr (by omega))
                                  omega
                                ·
                                  by_cases c16 : n < 2157
                                  · refine ⟨lgetD famJ3456M16 (n - 2093), ?_⟩
                                    have h := famJ3456M16_ok (n - 2093) (Finset.mem_range.mpr (by omega))
                                    omega
                                  ·
                                    by_cases c17 : n < 2221
                                    · refine ⟨lgetD famJ3456M17 (n - 2157), ?_⟩
                                      have h := famJ3456M17_ok (n - 2157) (Finset.mem_range.mpr (by omega))
                                      omega
                                    ·
                                      by_cases c18 : n < 2285
                                      · refine ⟨lgetD famJ3456M18 (n - 2221), ?_⟩
                                        have h := famJ3456M18_ok (n - 2221) (Finset.mem_range.mpr (by omega))
                                        omega
                                      ·
                                        by_cases c19 : n < 2349
                                        · refine ⟨lgetD famJ3456M19 (n - 2285), ?_⟩
                                          have h := famJ3456M19_ok (n - 2285) (Finset.mem_range.mpr (by omega))
                                          omega
                                        ·
                                          by_cases c20 : n < 2408
                                          · refine ⟨lgetD famJ3456M20 (n - 2349), ?_⟩
                                            have h := famJ3456M20_ok (n - 2349) (Finset.mem_range.mpr (by omega))
                                            omega
                                          · omega

theorem seed_J3456 : ∀ n, 1069 ≤ n → n + 1069 ≤ ∑ q ∈ labelsBelow DJ3456 2 1296, labelWeight q →
    ∃ u ⊆ labelsBelow DJ3456 2 1296, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable famJ3456Labels_nodup labelsBelow_DJ3456_1296 famJ3456_C (by decide)
    famJ3456_table

theorem weights_J3456 : ∀ q ∈ truncRowK DJ3456 2 9 7625, 1296 ≤ labelWeight q →
    labelWeight q ∈ ptsJ3456 := by decide

theorem margin_J3456 : ∀ w ∈ ptsJ3456, 1296 ≤ w ∧ w ≤ 7625 ∧
    w + 2 * 1069 ≤ (∑ q ∈ truncRowK DJ3456 2 9 w, labelWeight q) + 1 := by decide

theorem W0_J3456 :
    (∑ d ∈ DJ3456, (d ^ 2 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (1069 : ℚ) - 1 ≤
      (7625 : ℚ) * ((∑ d ∈ DJ3456, (d - 1 : ℚ)⁻¹) - 1) := by
  rw [B_J3456, sigma_J3456]; norm_num

/-- **Erdős 124 for `k = 2` and every tuple containing `{3, 4, 5, 6}`.** -/
theorem erdos124_of_contains_3456_k2 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({3, 4, 5, 6} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 2 :=
  erdos124_of_seed_dataK (D₀ := DJ3456) (k := 2) (J := 9) (Y := 1296) (W₀ := 7625)
    (E := 1069) (C := 3476) (L := ptsJ3456)
    (fun d hd ↦ by have := hD d hd; omega) DJ3456_ge hsub DJ3456_nonempty
    bound_J3456 (by decide) (by decide) (by decide)
    (by rw [sigma_J3456]; norm_num) W0_J3456
    seed_J3456 cap_J3456 (by decide) (by decide)
    weights_J3456 margin_J3456 (by decide) (by decide)


/-! ## Class 2: `D₀ = {3, 4, 5, 6, 7}`, `k = 2`, `Y = 343`, `E = 313`, `W₀ = 1459`, `J = 7` -/

def DJ34567 : Finset ℕ := {3, 4, 5, 6, 7}

def ptsJ34567 : List ℕ := [343, 625, 729, 1024, 1296, 1458]

theorem DJ34567_ge : ∀ d ∈ DJ34567, 2 ≤ d := by decide

theorem DJ34567_nonempty : DJ34567.Nonempty := by decide

theorem sigma_J34567 : ∑ d ∈ DJ34567, (d - 1 : ℚ)⁻¹ = 29 / 20 := by
  unfold DJ34567; norm_num

theorem B_J34567 : ∑ d ∈ DJ34567, (d ^ 2 : ℚ) * (d - 1 : ℚ)⁻¹ = 629 / 20 := by
  unfold DJ34567; norm_num

theorem bound_J34567 : ∀ p, p.1 ∈ DJ34567 → 2 ≤ p.2 → labelWeight p < 1459 → p.2 < 7 :=
  bound_of_powK DJ34567_ge (by decide)

/-- The seed labels below the cap `343` (the order matters for the bitmask table). -/
def famJ34567Labels : List (ℕ × ℕ) :=
  [(3, 2), (3, 3), (3, 4), (3, 5), (4, 2), (4, 3),
   (4, 4), (5, 2), (5, 3), (6, 2), (6, 3), (7, 2)]

theorem famJ34567Labels_nodup : famJ34567Labels.Nodup := by decide

theorem labelsBelow_DJ34567_343 : labelsBelow DJ34567 2 343 = famJ34567Labels.toFinset := by
  rw [labelsBelow_truncK (Y := 343) bound_J34567 (by decide) 343 (by decide) (by decide)]
  decide

theorem famJ34567_C : ∑ q ∈ famJ34567Labels.toFinset, labelWeight q = 1147 := by decide

theorem cap_J34567 : ∑ q ∈ labelsBelow DJ34567 2 343, labelWeight q = 1147 := by
  rw [labelsBelow_DJ34567_343]; exact famJ34567_C

def famJ34567M0 : List ℕ :=
  [310, 1185, 523, 41, 195, 2822, 578, 96, 1200, 311,
   56, 12, 1569, 705, 2823, 579, 97, 1201, 423, 57,
   13, 42, 594, 112, 68, 438, 2241, 28, 169, 721,
   43, 595, 113, 69, 98, 184, 29, 58, 14, 553,
   84, 225, 2257, 99, 185, 141, 59, 15, 240, 85,
   114, 70, 156, 1297, 30, 171, 525, 241, 197, 115,
   71, 157, 186, 31]

def famJ34567M1 : List ℕ :=
  [265, 212, 555, 86, 227, 581, 610, 187, 143, 570,
   213, 44, 87, 321, 1425, 158, 281, 653, 266, 527,
   45, 199, 626, 582, 100, 393, 542, 60, 214, 337,
   709, 322, 408, 101, 282, 543, 61, 215, 46, 598,
   116, 409, 2289, 283, 655, 173, 725, 47, 599, 117,
   1937, 102, 188, 1329, 62, 296, 339, 711, 229, 410,
   103, 189, 1441, 63]

def famJ34567M2 : List ℕ :=
  [297, 244, 2701, 118, 352, 613, 794, 312, 175, 727,
   245, 2590, 119, 353, 1457, 190, 313, 269, 298, 559,
   368, 231, 1428, 614, 191, 425, 574, 299, 246, 369,
   325, 354, 440, 285, 314, 270, 809, 247, 481, 630,
   355, 441, 397, 315, 271, 496, 341, 370, 326, 412,
   1969, 286, 427, 781, 497, 453, 371, 327, 72, 442,
   287, 937, 468, 811]

def famJ34567M3 : List ℕ :=
  [342, 483, 837, 73, 443, 399, 826, 469, 300, 343,
   88, 2622, 414, 953, 909, 827, 783, 301, 455, 89,
   838, 74, 1178, 798, 316, 470, 1009, 965, 201, 839,
   75, 954, 799, 317, 471, 216, 854, 90, 2829, 585,
   955, 911, 429, 981, 217, 855, 91, 1136, 358, 444,
   2531, 318, 1193, 813, 967, 203, 1137, 359, 104, 1208,
   319, 982, 218, 1577]

def famJ34567M4 : List ℕ :=
  [374, 1249, 587, 105, 1209, 431, 983, 219, 1264, 375,
   120, 76, 446, 2249, 941, 1195, 729, 1265, 487, 121,
   77, 106, 1210, 830, 1289, 502, 1579, 92, 233, 871,
   107, 1211, 831, 1594, 503, 248, 93, 122, 78, 617,
   1305, 943, 1290, 731, 249, 205, 123, 79, 958, 1417,
   1566, 1084, 220, 1361, 94, 235, 589, 618, 1306, 1567,
   1085, 221, 250, 95]

def famJ34567M5 : List ℕ :=
  [329, 1433, 619, 1307, 1679, 1197, 1015, 251, 207, 634,
   590, 108, 1212, 2281, 1086, 222, 345, 717, 330, 591,
   109, 1213, 2170, 1087, 223, 457, 606, 124, 1376, 1637,
   1818, 1336, 472, 733, 346, 607, 125, 1377, 110, 1214,
   1337, 473, 1322, 347, 719, 237, 2269, 111, 1215, 1449,
   1598, 734, 252, 1393, 126, 360, 621, 1309, 1338, 474,
   735, 253, 1505, 127]

def famJ34567M6 : List ℕ :=
  [361, 1465, 1421, 1339, 475, 1520, 858, 376, 239, 1436,
   622, 1310, 1451, 985, 1521, 254, 377, 333, 362, 623,
   1311, 1961, 1492, 1835, 255, 489, 638, 363, 1467, 1423,
   1850, 986, 504, 349, 378, 334, 873, 1977, 1933, 1851,
   987, 505, 461, 379, 335, 1098, 2301, 1822, 1340, 476,
   2033, 350, 491, 845, 874, 1978, 1823, 1341, 477, 506,
   351, 1001, 3033, 875]

def famJ34567M7 : List ℕ :=
  [1979, 1935, 1453, 2005, 507, 463, 890, 846, 364, 1468,
   2537, 1342, 478, 1017, 973, 891, 847, 365, 1128, 2426,
   1343, 479, 1242, 862, 380, 3035, 1611, 1129, 2427, 1455,
   989, 1018, 863, 381, 1144, 366, 1470, 2539, 1965, 2922,
   1019, 975, 493, 1145, 367, 1130, 3049, 1854, 990, 508,
   3983, 382, 1257, 877, 1131, 2938, 1855, 991, 509, 1272,
   383, 1146, 1102, 1641]

def famJ34567M8 : List ℕ :=
  [2939, 1967, 2413, 1755, 1273, 495, 1147, 878, 1982, 2428]

theorem famJ34567M0_ok : ∀ i ∈ Finset.range 64,
    maskSum famJ34567Labels (lgetD famJ34567M0 i) = i + 313 := by decide

theorem famJ34567M1_ok : ∀ i ∈ Finset.range 64,
    maskSum famJ34567Labels (lgetD famJ34567M1 i) = i + 377 := by decide

theorem famJ34567M2_ok : ∀ i ∈ Finset.range 64,
    maskSum famJ34567Labels (lgetD famJ34567M2 i) = i + 441 := by decide

theorem famJ34567M3_ok : ∀ i ∈ Finset.range 64,
    maskSum famJ34567Labels (lgetD famJ34567M3 i) = i + 505 := by decide

theorem famJ34567M4_ok : ∀ i ∈ Finset.range 64,
    maskSum famJ34567Labels (lgetD famJ34567M4 i) = i + 569 := by decide

theorem famJ34567M5_ok : ∀ i ∈ Finset.range 64,
    maskSum famJ34567Labels (lgetD famJ34567M5 i) = i + 633 := by decide

theorem famJ34567M6_ok : ∀ i ∈ Finset.range 64,
    maskSum famJ34567Labels (lgetD famJ34567M6 i) = i + 697 := by decide

theorem famJ34567M7_ok : ∀ i ∈ Finset.range 64,
    maskSum famJ34567Labels (lgetD famJ34567M7 i) = i + 761 := by decide

theorem famJ34567M8_ok : ∀ i ∈ Finset.range 10,
    maskSum famJ34567Labels (lgetD famJ34567M8 i) = i + 825 := by decide

theorem famJ34567_table : ∀ n, 313 ≤ n → n ≤ 834 → ∃ m, maskSum famJ34567Labels m = n := by
  intro n h1 h2
  by_cases c0 : n < 377
  · refine ⟨lgetD famJ34567M0 (n - 313), ?_⟩
    have h := famJ34567M0_ok (n - 313) (Finset.mem_range.mpr (by omega))
    omega
  ·
    by_cases c1 : n < 441
    · refine ⟨lgetD famJ34567M1 (n - 377), ?_⟩
      have h := famJ34567M1_ok (n - 377) (Finset.mem_range.mpr (by omega))
      omega
    ·
      by_cases c2 : n < 505
      · refine ⟨lgetD famJ34567M2 (n - 441), ?_⟩
        have h := famJ34567M2_ok (n - 441) (Finset.mem_range.mpr (by omega))
        omega
      ·
        by_cases c3 : n < 569
        · refine ⟨lgetD famJ34567M3 (n - 505), ?_⟩
          have h := famJ34567M3_ok (n - 505) (Finset.mem_range.mpr (by omega))
          omega
        ·
          by_cases c4 : n < 633
          · refine ⟨lgetD famJ34567M4 (n - 569), ?_⟩
            have h := famJ34567M4_ok (n - 569) (Finset.mem_range.mpr (by omega))
            omega
          ·
            by_cases c5 : n < 697
            · refine ⟨lgetD famJ34567M5 (n - 633), ?_⟩
              have h := famJ34567M5_ok (n - 633) (Finset.mem_range.mpr (by omega))
              omega
            ·
              by_cases c6 : n < 761
              · refine ⟨lgetD famJ34567M6 (n - 697), ?_⟩
                have h := famJ34567M6_ok (n - 697) (Finset.mem_range.mpr (by omega))
                omega
              ·
                by_cases c7 : n < 825
                · refine ⟨lgetD famJ34567M7 (n - 761), ?_⟩
                  have h := famJ34567M7_ok (n - 761) (Finset.mem_range.mpr (by omega))
                  omega
                ·
                  by_cases c8 : n < 835
                  · refine ⟨lgetD famJ34567M8 (n - 825), ?_⟩
                    have h := famJ34567M8_ok (n - 825) (Finset.mem_range.mpr (by omega))
                    omega
                  · omega

theorem seed_J34567 : ∀ n, 313 ≤ n → n + 313 ≤ ∑ q ∈ labelsBelow DJ34567 2 343, labelWeight q →
    ∃ u ⊆ labelsBelow DJ34567 2 343, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable famJ34567Labels_nodup labelsBelow_DJ34567_343 famJ34567_C (by decide)
    famJ34567_table

theorem weights_J34567 : ∀ q ∈ truncRowK DJ34567 2 7 1459, 343 ≤ labelWeight q →
    labelWeight q ∈ ptsJ34567 := by decide

theorem margin_J34567 : ∀ w ∈ ptsJ34567, 343 ≤ w ∧ w ≤ 1459 ∧
    w + 2 * 313 ≤ (∑ q ∈ truncRowK DJ34567 2 7 w, labelWeight q) + 1 := by decide

theorem W0_J34567 :
    (∑ d ∈ DJ34567, (d ^ 2 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (313 : ℚ) - 1 ≤
      (1459 : ℚ) * ((∑ d ∈ DJ34567, (d - 1 : ℚ)⁻¹) - 1) := by
  rw [B_J34567, sigma_J34567]; norm_num

/-- **Erdős 124 for `k = 2` and every tuple containing `{3, 4, 5, 6, 7}`.** -/
theorem erdos124_of_contains_34567_k2 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({3, 4, 5, 6, 7} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 2 :=
  erdos124_of_seed_dataK (D₀ := DJ34567) (k := 2) (J := 7) (Y := 343) (W₀ := 1459)
    (E := 313) (C := 1147) (L := ptsJ34567)
    (fun d hd ↦ by have := hD d hd; omega) DJ34567_ge hsub DJ34567_nonempty
    bound_J34567 (by decide) (by decide) (by decide)
    (by rw [sigma_J34567]; norm_num) W0_J34567
    seed_J34567 cap_J34567 (by decide) (by decide)
    weights_J34567 margin_J34567 (by decide) (by decide)

end Erdos124.Paper.ClassJ
