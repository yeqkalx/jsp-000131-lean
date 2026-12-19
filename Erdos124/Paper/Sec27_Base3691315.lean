import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 9, 13, 15}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 9, 13, 15}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `306` entries for the `12` smallest labels of the row; the remaining
`31` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·180 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3691315

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 9, 13, 15}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 180

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (13, 1),
   (15, 1), (3, 3), (6, 2), (3, 4), (9, 2),
   (13, 2), (6, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (13, 1),
   (15, 1), (3, 3), (6, 2), (3, 4), (9, 2),
   (13, 2), (6, 3), (15, 2), (3, 5), (3, 6),
   (9, 3), (6, 4), (3, 7), (13, 3), (15, 3),
   (3, 8), (9, 4), (6, 5), (3, 9), (13, 4),
   (6, 6), (15, 4), (3, 10), (9, 5), (3, 11),
   (6, 7), (13, 5), (3, 12), (9, 6), (15, 5),
   (3, 13), (6, 8), (3, 14), (9, 7), (13, 6),
   (6, 9), (15, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 485 + 180 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     493, 478, 1040, 494, 479, 1041, 495, 502, 1042, 783, 503, 1043,
     806, 509, 1045, 807, 510, 1046, 813, 511, 1047, 814, 799, 1053,
     815, 822, 1054, 839, 823, 1055, 845, 829, 1078, 846, 830, 1079,
     847, 831, 1085, 870, 855, 1086, 871, 861, 1087, 877, 862, 1111,
     878, 863, 1117, 879, 886, 1118, 941, 887, 1119, 942, 893, 1142,
     943, 894, 1143, 967]
  , [     895, 1149, 973, 957, 1150, 974, 958, 1151, 975, 959, 1213, 998,
     983, 1214, 999, 989, 1215, 1005, 990, 1239, 1006, 991, 1245, 1007,
     1014, 1246, 2127, 1015, 1247, 2150, 1021, 1270, 2151, 1022, 1271, 2157,
     1023, 1277, 2158, 1319, 1278, 2159, 1325, 1279, 2221, 1326, 1311, 2222,
     1327, 1334, 2223, 1351, 1335, 2247, 1357, 1341, 2253, 1358, 1342, 2254,
     1359, 1343, 2255, 1382]
  , [     1367, 2278, 1383, 1373, 2279, 1389, 1374, 2285, 1390, 1375, 2286, 1391,
     1398, 2287, 1453, 1399, 2319, 1454, 1405, 2342, 1455, 1406, 2343, 1479,
     1407, 2349, 1485, 1469, 2350, 1486, 1470, 2351, 1487, 1471, 2375, 1510,
     1495, 2381, 1511, 1501, 2382, 1517, 1502, 2383, 1518, 1503, 2406, 1519,
     1526, 2407, 1807, 1527, 2413, 1830, 1533, 2414, 1831, 1534, 2415, 1837,
     1535, 2477, 1838, 1823]
  , [     2478, 1839, 1846, 2479, 1863, 1847, 2503, 1869, 1853, 2509, 1870, 1854,
     2510, 1871, 1855, 2511, 1894, 1879, 2534, 1895, 1885, 2535, 1901, 1886,
     2541, 1902, 1887, 2542, 1903, 1910, 2543, 1965, 1911, 2831, 1966, 1917,
     2854, 1967, 1918, 2855, 1991, 1919, 2861, 1997, 1981, 2862, 1998, 1982,
     2863, 1999, 1983, 2887, 2022, 2007, 2893, 2023, 2013, 2894, 2029, 2014,
     2895, 2030, 2015, 2918]
  , [     2031, 2038, 2919, 2909, 2039, 2925, 2910, 2045, 2926, 2911, 2046, 2927,
     2934, 2047, 2989, 2935, 3167, 2990, 2941, 3190, 2991, 2942, 3191, 3015,
     2943, 3197, 3021, 3005, 3198, 3022, 3006, 3199, 3023, 3007, 3261, 3046,
     3031, 3262, 3047, 3037, 3263, 3053, 3038, 3287, 3054, 3039, 3293, 3055,
     3062, 3294]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 306,
    maskSum lsU (getMask i) = i + 180 := by decide

theorem M_ok : ∀ i ∈ Finset.range 306,
    maskSum lsU (getMask i) = i + 180 := by
  intro i hi
  have hi' : i < 306 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 180 ≤ n → n ≤ 485 → ∃ m, maskSum lsU m = n := by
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

end Erdos124.Paper.Base3691315
