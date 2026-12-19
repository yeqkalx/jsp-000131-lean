import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 9, 11, 13}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 9, 11, 13}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `267` entries for the `12` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·157 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3791113

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 9, 11, 13}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 157

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (11, 1),
   (13, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (11, 2), (13, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (9, 1), (11, 1),
   (13, 1), (3, 3), (7, 2), (3, 4), (9, 2),
   (11, 2), (13, 2), (3, 5), (7, 3), (3, 6),
   (9, 3), (11, 3), (3, 7), (13, 3), (7, 4),
   (3, 8), (9, 4), (11, 4), (7, 5), (3, 9),
   (13, 4), (3, 10), (9, 5), (7, 6), (11, 5),
   (3, 11), (13, 5), (3, 12), (9, 6), (7, 7),
   (3, 13), (11, 6), (3, 14), (9, 7), (13, 6),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 423 + 157 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     382, 399, 412, 383, 428, 413, 436, 429, 769, 414, 451, 430,
     415, 438, 431, 444, 439, 773, 445, 455, 468, 461, 446, 469,
     496, 447, 781, 470, 463, 476, 471, 492, 477, 500, 493, 791,
     478, 797, 494, 479, 502, 495, 508, 503, 799, 509, 815, 828,
     823, 510, 829, 839, 511, 845, 830, 853, 880, 831, 1213, 854,
     847, 860, 855, 876]
  , [     861, 884, 877, 928, 862, 1244, 878, 863, 886, 879, 892, 887,
     932, 893, 944, 910, 1270, 894, 911, 924, 895, 940, 925, 948,
     941, 1278, 926, 963, 942, 927, 950, 943, 956, 951, 2243, 957,
     967, 980, 973, 958, 981, 1008, 959, 1440, 982, 975, 988, 983,
     1004, 989, 1012, 1005, 1444, 990, 1456, 1006, 991, 1014, 1007, 1020,
     1015, 1452, 1021, 1460]
  , [     1453, 1793, 1022, 1475, 1454, 1023, 1462, 1455, 1468, 1463, 1797, 1469,
     1479, 1492, 1485, 1470, 1493, 1520, 1471, 1805, 1494, 1487, 1500, 1495,
     1516, 1501, 1524, 1517, 1815, 1502, 1821, 1518, 1503, 1526, 1519, 1532,
     1527, 1823, 1533, 1839, 1852, 1847, 1534, 1853, 1863, 1535, 1869, 1854,
     1877, 1904, 1855, 2499, 1878, 1871, 1884, 1879, 1900, 1885, 1908, 1901,
     1952, 1886, 2509, 1902]
  , [     1887, 1910, 1903, 1916, 1911, 1956, 1917, 1968, 1934, 2525, 1918, 1935,
     1948, 1919, 1964, 1949, 1972, 1965, 2543, 1950, 1987, 1966, 1951, 1974,
     1967, 1980, 1975, 2877, 1981, 1991, 2004, 1997, 1982, 2005, 2032, 1983,
     2902, 2006, 1999, 2012, 2007, 2028, 2013, 2036, 2029, 2910, 2014, 2926,
     2030, 2015, 2038, 2031, 2044, 2039, 2941, 2045, 2958, 3318, 2942, 2046,
     2972, 2943, 2047, 2973]
  , [     2996, 2989, 3326, 2974, 3011, 2990, 2975, 2998, 2991, 3004, 2999]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 267,
    maskSum lsU (getMask i) = i + 157 := by decide

theorem M_ok : ∀ i ∈ Finset.range 267,
    maskSum lsU (getMask i) = i + 157 := by
  intro i hi
  have hi' : i < 267 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 157 ≤ n → n ≤ 423 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 157), ?_⟩
  have h := M_ok (n - 157) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 157 ≤ n → n + 157 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 157 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 157 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (157 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3791113
