import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 12, 13}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 12, 13}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `333` entries for the `12` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·136 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791213

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 12, 13}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 136

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (12, 1),
   (13, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (12, 2), (13, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (12, 1),
   (13, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (12, 2), (13, 2), (3, 5), (7, 3), (3, 6),
   (9, 3), (12, 3), (3, 7), (13, 3), (7, 4),
   (3, 8), (9, 4), (7, 5), (3, 9), (12, 4),
   (13, 4), (3, 10), (9, 5), (7, 6), (3, 11),
   (12, 5), (13, 5), (3, 12), (9, 6), (7, 7),
   (3, 13), (12, 6), (3, 14), (9, 7), (13, 6),
   (7, 8), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 468 + 136 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     335, 358, 348, 343, 359, 349, 365, 371, 1024, 350, 366, 1025,
     351, 367, 418, 380, 375, 419, 381, 398, 1029, 448, 382, 422,
     412, 383, 423, 413, 429, 435, 452, 414, 430, 453, 415, 431,
     465, 444, 439, 460, 445, 482, 461, 467, 446, 469, 462, 447,
     787, 463, 486, 476, 471, 487, 477, 493, 499, 791, 478, 494,
     813, 479, 495, 798]
  , [     508, 503, 799, 509, 849, 828, 823, 510, 829, 866, 511, 851,
     830, 853, 846, 831, 1187, 847, 870, 860, 855, 871, 861, 877,
     883, 1191, 862, 878, 1203, 863, 879, 930, 892, 887, 931, 893,
     910, 1207, 960, 894, 934, 924, 895, 935, 925, 941, 947, 964,
     926, 942, 965, 927, 943, 977, 956, 951, 972, 957, 994, 973,
     979, 958, 981, 974]
  , [     959, 1311, 975, 998, 988, 983, 999, 989, 1005, 1011, 1363, 990,
     1006, 1358, 991, 1007, 1359, 1020, 1015, 1367, 1021, 1373, 1389, 1395,
     1022, 1374, 1390, 1023, 1375, 1391, 1442, 1404, 1399, 1443, 1405, 1422,
     2366, 1472, 1406, 1446, 1436, 1407, 1447, 1437, 1453, 1459, 1476, 1438,
     1454, 1477, 1439, 1455, 1489, 1468, 1463, 1484, 1469, 1506, 1485, 1491,
     1470, 1493, 1486, 1471]
  , [     1811, 1487, 1510, 1500, 1495, 1511, 1501, 1517, 1523, 1815, 1502, 1518,
     1837, 1503, 1519, 1822, 1532, 1527, 1823, 1533, 1873, 1852, 1847, 1534,
     1853, 1890, 1535, 1875, 1854, 1877, 1870, 1855, 2541, 1871, 1894, 1884,
     1879, 1895, 1885, 1901, 1907, 2556, 1886, 1902, 2557, 1887, 1903, 1954,
     1916, 1911, 1955, 1917, 1934, 2878, 1984, 1918, 1958, 1948, 1919, 1959,
     1949, 1965, 1971, 1988]
  , [     1950, 1966, 1989, 1951, 1967, 2001, 1980, 1975, 1996, 1981, 2018, 1997,
     2003, 1982, 2005, 1998, 1983, 2982, 1999, 2022, 2012, 2007, 2023, 2013,
     2029, 2035, 2990, 2014, 2030, 2991, 2015, 2031, 2999, 2044, 2039, 3042,
     2045, 3027, 3006, 3029, 2046, 3007, 3359, 2047, 3046, 3036, 3031, 3047,
     3037, 3053, 3059, 3411, 3038, 3054, 3406, 3039, 3055, 3407, 3068, 3063,
     3415, 3069, 3421, 3437]
  , [     3443, 3070, 3422, 3438, 3071, 3423, 3439, 3490, 3452, 3447, 3491, 3453,
     3470]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 333,
    maskSum lsU (getMask i) = i + 136 := by decide

theorem M_ok : ∀ i ∈ Finset.range 333,
    maskSum lsU (getMask i) = i + 136 := by
  intro i hi
  have hi' : i < 333 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 136 ≤ n → n ≤ 468 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 136), ?_⟩
  have h := M_ok (n - 136) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 136 ≤ n → n + 136 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 136 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 136 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (136 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3791213
