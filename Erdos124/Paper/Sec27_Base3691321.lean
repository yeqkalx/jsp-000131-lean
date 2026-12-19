import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 9, 13, 21}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 9, 13, 21}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `312` entries for the `12` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·180 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3691321

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 9, 13, 21}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 180

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (13, 1),
   (21, 1), (3, 3), (6, 2), (3, 4), (9, 2),
   (13, 2), (6, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (13, 1),
   (21, 1), (3, 3), (6, 2), (3, 4), (9, 2),
   (13, 2), (6, 3), (3, 5), (21, 2), (3, 6),
   (9, 3), (6, 4), (3, 7), (13, 3), (3, 8),
   (9, 4), (6, 5), (21, 3), (3, 9), (13, 4),
   (6, 6), (3, 10), (9, 5), (3, 11), (21, 4),
   (6, 7), (13, 5), (3, 12), (9, 6), (3, 13),
   (6, 8), (21, 5), (3, 14), (9, 7), (13, 6),
   (6, 9), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 491 + 180 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     486, 478, 1040, 487, 479, 1041, 493, 499, 1042, 494, 501, 1043,
     495, 502, 1045, 805, 503, 1046, 806, 509, 1047, 807, 510, 1053,
     813, 511, 1054, 814, 821, 1055, 815, 822, 1075, 846, 823, 1077,
     847, 829, 1078, 867, 830, 1079, 869, 831, 1085, 870, 862, 1086,
     871, 863, 1087, 877, 883, 1118, 878, 885, 1119, 879, 886, 1139,
     941, 887, 1141, 942]
  , [     893, 1142, 943, 894, 1143, 974, 895, 1149, 975, 957, 1150, 995,
     958, 1151, 997, 959, 1213, 998, 990, 1214, 999, 991, 1215, 1005,
     1011, 1246, 1006, 1013, 1247, 1007, 1014, 1267, 2149, 1015, 1269, 2150,
     1021, 1270, 2151, 1022, 1271, 2157, 1023, 1277, 2158, 1319, 1278, 2159,
     1325, 1279, 2221, 1326, 1333, 2222, 1327, 1334, 2223, 1358, 1335, 2254,
     1359, 1341, 2255, 1379]
  , [     1342, 2275, 1381, 1343, 2277, 1382, 1374, 2278, 1383, 1375, 2279, 1389,
     1395, 2285, 1390, 1397, 2286, 1391, 1398, 2287, 1453, 1399, 2341, 1454,
     1405, 2342, 1455, 1406, 2343, 1486, 1407, 2349, 1487, 1469, 2350, 1507,
     1470, 2351, 1509, 1471, 2382, 1510, 1502, 2383, 1511, 1503, 2403, 1517,
     1523, 2405, 1518, 1525, 2406, 1519, 1526, 2407, 1829, 1527, 2413, 1830,
     1533, 2414, 1831, 1534]
  , [     2415, 1837, 1535, 2477, 1838, 1845, 2478, 1839, 1846, 2479, 1870, 1847,
     2510, 1871, 1853, 2511, 1891, 1854, 2531, 1893, 1855, 2533, 1894, 1886,
     2534, 1895, 1887, 2535, 1901, 1907, 2541, 1902, 1909, 2542, 1903, 1910,
     2543, 1965, 1911, 2853, 1966, 1917, 2854, 1967, 1918, 2855, 1998, 1919,
     2861, 1999, 1981, 2862, 2019, 1982, 2863, 2021, 1983, 2894, 2022, 2014,
     2895, 2023, 2015, 2915]
  , [     2029, 2035, 2917, 2030, 2037, 2918, 2031, 2038, 2919, 2911, 2039, 2925,
     2931, 2045, 2926, 2933, 2046, 2927, 2934, 2047, 2989, 2935, 3189, 2990,
     2941, 3190, 2991, 2942, 3191, 3022, 2943, 3197, 3023, 3005, 3198, 3043,
     3006, 3199, 3045, 3007, 3261, 3046, 3038, 3262, 3047, 3039, 3263, 3053,
     3059, 3294, 3054, 3061, 3295, 3055, 3062, 3315]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 312,
    maskSum lsU (getMask i) = i + 180 := by decide

theorem M_ok : ∀ i ∈ Finset.range 312,
    maskSum lsU (getMask i) = i + 180 := by
  intro i hi
  have hi' : i < 312 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 180 ≤ n → n ≤ 491 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 180), ?_⟩
  have h := M_ok (n - 180) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 180 ≤ n → n + 180 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 180 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 180 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (180 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3691321
