import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 5, 8, 9, 16}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 5, 8, 9, 16}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `696` entries for the `13` smallest labels of the row; the remaining
`27` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·117 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base458916

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 5, 8, 9, 16}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 117

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (9, 1), (4, 2),
   (16, 1), (5, 2), (4, 3), (8, 2), (9, 2),
   (5, 3), (4, 4), (16, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (5, 1), (8, 1), (9, 1), (4, 2),
   (16, 1), (5, 2), (4, 3), (8, 2), (9, 2),
   (5, 3), (4, 4), (16, 2), (8, 3), (5, 4),
   (9, 3), (4, 5), (5, 5), (4, 6), (8, 4),
   (16, 3), (9, 4), (5, 6), (4, 7), (8, 5),
   (9, 5), (4, 8), (16, 4), (5, 7), (4, 9),
   (8, 6), (5, 8), (9, 6), (4, 10), (16, 5),
   (5, 9), (8, 7), (4, 11), (9, 7), (5, 10)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 812 + 117 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     189, 190, 218, 586, 240, 191, 219, 587, 241, 221, 222, 384,
     244, 243, 223, 385, 245, 246, 250, 388, 387, 247, 251, 389,
     390, 253, 254, 400, 391, 395, 255, 401, 397, 398, 630, 404,
     403, 399, 631, 405, 406, 410, 637, 432, 407, 411, 651, 433,
     413, 414, 458, 436, 435, 415, 459, 437, 438, 442, 462, 1103,
     439, 443, 463, 1114]
  , [     445, 446, 474, 714, 496, 447, 475, 715, 497, 477, 478, 718,
     500, 499, 479, 719, 501, 502, 506, 730, 1157, 503, 507, 731,
     1168, 509, 510, 734, 896, 756, 511, 735, 897, 757, 758, 762,
     900, 899, 759, 763, 901, 902, 765, 766, 912, 903, 907, 767,
     913, 909, 910, 1227, 916, 915, 911, 1230, 917, 918, 922, 1231,
     944, 919, 923, 1242]
  , [     945, 925, 926, 970, 948, 947, 927, 971, 949, 950, 954, 974,
     1409, 951, 955, 975, 1412, 957, 958, 986, 1413, 1008, 959, 987,
     1424, 1009, 989, 990, 1425, 1012, 1011, 991, 1428, 1013, 1014, 1018,
     1429, 1430, 1015, 1019, 1456, 1431, 1021, 1022, 1457, 1437, 1438, 1023,
     1460, 1459, 1439, 1483, 1461, 1462, 1466, 1486, 2102, 1463, 1467, 1487,
     2103, 1469, 1470, 1498]
  , [     1738, 1520, 1471, 1499, 1739, 1521, 1501, 1502, 1742, 1524, 1523, 1503,
     1743, 1525, 1526, 1530, 1754, 2166, 1527, 1531, 1755, 2167, 1533, 1534,
     1758, 1920, 1780, 1535, 1759, 1921, 1781, 1782, 1786, 1924, 1923, 1783,
     1787, 1925, 1926, 1789, 1790, 1936, 1927, 1931, 1791, 1937, 1933, 1934,
     2205, 1940, 1939, 1935, 2227, 1941, 1942, 1946, 2230, 1968, 1943, 1947,
     2231, 1969, 1949, 1950]
  , [     1994, 1972, 1971, 1951, 1995, 1973, 1974, 1978, 1998, 2269, 1975, 1979,
     1999, 2291, 1981, 1982, 2010, 2294, 2032, 1983, 2011, 2295, 2033, 2013,
     2014, 2301, 2036, 2035, 2015, 2443, 2037, 2038, 2042, 2446, 2678, 2039,
     2043, 2447, 2679, 2045, 2046, 2458, 2685, 2480, 2047, 2459, 2699, 2481,
     2461, 2462, 2506, 2484, 2483, 2463, 2507, 2485, 2486, 2490, 2510, 3151,
     2487, 2491, 2511, 3162]
  , [     2493, 2494, 2522, 2762, 2544, 2495, 2523, 2763, 2545, 2525, 2526, 2766,
     2548, 2547, 2527, 2767, 2549, 2550, 2554, 2778, 3205, 2551, 2555, 2779,
     3216, 2557, 2558, 2782, 2944, 2804, 2559, 2783, 2945, 2805, 2806, 2810,
     2948, 2947, 2807, 2811, 2949, 2950, 2813, 2814, 2960, 2951, 2955, 2815,
     2961, 2957, 2958, 3275, 2964, 2963, 2959, 3278, 2965, 2966, 2970, 3279,
     2992, 2967, 2971, 3290]
  , [     2993, 2973, 2974, 3018, 2996, 2995, 2975, 3019, 2997, 2998, 3002, 3022,
     3457, 2999, 3003, 3023, 3460, 3005, 3006, 3034, 3461, 3056, 3007, 3035,
     3472, 3057, 3037, 3038, 3473, 3060, 3059, 3039, 3476, 3061, 3062, 3066,
     3477, 3478, 3063, 3067, 3504, 3479, 3069, 3070, 3505, 3485, 3486, 3071,
     3508, 3507, 3487, 3531, 3509, 3510, 3514, 3534, 6198, 3511, 3515, 3535,
     6199, 3517, 3518, 3546]
  , [     3786, 3568, 3519, 3547, 3787, 3569, 3549, 3550, 3790, 3572, 3571, 3551,
     3791, 3573, 3574, 3578, 3802, 6262, 3575, 3579, 3803, 6263, 3581, 3582,
     3806, 3968, 3828, 3583, 3807, 3969, 3829, 3830, 3834, 3972, 3971, 3831,
     3835, 3973, 3974, 3837, 3838, 3984, 3975, 3979, 3839, 3985, 3981, 3982,
     6301, 3988, 3987, 3983, 6323, 3989, 3990, 3994, 6326, 4016, 3991, 3995,
     6327, 4017, 3997, 3998]
  , [     4042, 4020, 4019, 3999, 4043, 4021, 4022, 4026, 4046, 6365, 4023, 4027,
     4047, 6387, 4029, 4030, 4058, 6390, 4080, 4031, 4059, 6391, 4081, 4061,
     4062, 6397, 4084, 4083, 4063, 6539, 4085, 4086, 4090, 6542, 6774, 4087,
     4091, 6543, 6775, 4093, 4094, 6554, 6781, 6576, 4095, 6555, 6795, 6577,
     6557, 6558, 6602, 6580, 6579, 6559, 6603, 6581, 6582, 6586, 6606, 7247,
     6583, 6587, 6607, 7258]
  , [     6589, 6590, 6618, 6858, 6640, 6591, 6619, 6859, 6641, 6621, 6622, 6862,
     6644, 6643, 6623, 6863, 6645, 6646, 6650, 6874, 7301, 6647, 6651, 6875,
     7312, 6653, 6654, 6878, 7040, 6900, 6655, 6879, 7041, 6901, 6902, 6906,
     7044, 7043, 6903, 6907, 7045, 7046, 6909, 6910, 7056, 7047, 7051, 6911,
     7057, 7053, 7054, 7371, 7060, 7059, 7055, 7374, 7061, 7062, 7066, 7375,
     7088, 7063, 7067, 7386]
  , [     7089, 7069, 7070, 7114, 7092, 7091, 7071, 7115, 7093, 7094, 7098, 7118,
     7553, 7095, 7099, 7119, 7556, 7101, 7102, 7130, 7557, 7152, 7103, 7131,
     7568, 7153, 7133, 7134, 7569, 7156, 7155, 7135, 7572, 7157, 7158, 7162,
     7573, 7574, 7159, 7163, 7600, 7575, 7165, 7166, 7601, 7581, 7582, 7167,
     7604, 7603, 7583, 7627, 7605, 7606, 7610, 7630]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 696,
    maskSum lsU (getMask i) = i + 117 := by decide

theorem M_ok : ∀ i ∈ Finset.range 696,
    maskSum lsU (getMask i) = i + 117 := by
  intro i hi
  have hi' : i < 696 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 117 ≤ n → n ≤ 812 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 117), ?_⟩
  have h := M_ok (n - 117) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 117 ≤ n → n + 117 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 117 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 117 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (117 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base458916
