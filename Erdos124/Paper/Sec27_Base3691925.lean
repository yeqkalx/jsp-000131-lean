import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 9, 19, 25}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 9, 19, 25}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `429` entries for the `11` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·42 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3691925

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 9, 19, 25}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 42

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (19, 1),
   (25, 1), (3, 3), (6, 2), (3, 4), (9, 2),
   (6, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (19, 1),
   (25, 1), (3, 3), (6, 2), (3, 4), (9, 2),
   (6, 3), (3, 5), (19, 2), (25, 2), (3, 6),
   (9, 3), (6, 4), (3, 7), (3, 8), (9, 4),
   (19, 3), (6, 5), (25, 3), (3, 9), (6, 6),
   (3, 10), (9, 5), (19, 4), (3, 11), (6, 7),
   (25, 4), (3, 12), (9, 6), (3, 13), (6, 8),
   (19, 5), (3, 14), (9, 7), (25, 5), (6, 9),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 470 + 42 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     70, 30, 48, 71, 31, 49, 77, 46, 50, 78, 47, 51,
     79, 83, 53, 141, 85, 54, 142, 86, 55, 143, 87, 61,
     193, 93, 62, 194, 94, 63, 195, 95, 113, 197, 110, 114,
     198, 111, 115, 199, 159, 117, 205, 174, 118, 206, 175, 119,
     207, 211, 125, 261, 213, 126, 262, 214, 127, 263, 215, 189,
     269, 221, 190, 270]
  , [     222, 191, 271, 223, 241, 321, 238, 242, 322, 239, 243, 323,
     279, 245, 325, 285, 246, 326, 286, 247, 327, 287, 253, 333,
     302, 254, 334, 303, 255, 335, 339, 309, 397, 341, 310, 398,
     342, 311, 399, 343, 317, 449, 349, 318, 450, 350, 319, 451,
     351, 369, 453, 366, 370, 454, 367, 371, 455, 415, 373, 461,
     430, 374, 462, 431]
  , [     375, 463, 467, 381, 773, 469, 382, 774, 470, 383, 775, 471,
     445, 781, 477, 446, 782, 478, 447, 783, 479, 497, 833, 494,
     498, 834, 495, 499, 835, 791, 501, 837, 797, 502, 838, 798,
     503, 839, 799, 509, 845, 814, 510, 846, 815, 511, 847, 851,
     821, 909, 853, 822, 910, 854, 823, 911, 855, 829, 961, 861,
     830, 962, 862, 831]
  , [     963, 863, 881, 965, 878, 882, 966, 879, 883, 967, 927, 885,
     973, 942, 886, 974, 943, 887, 975, 979, 893, 1093, 981, 894,
     1094, 982, 895, 1095, 983, 957, 1101, 989, 958, 1102, 990, 959,
     1103, 991, 1009, 1165, 1006, 1010, 1166, 1007, 1011, 1167, 1111, 1013,
     1217, 1117, 1014, 1218, 1118, 1015, 1219, 1119, 1021, 1221, 1134, 1022,
     1222, 1135, 1023, 1223]
  , [     1183, 1141, 1229, 1198, 1142, 1230, 1199, 1143, 1231, 1235, 1149, 1285,
     1237, 1150, 1286, 1238, 1151, 1287, 1239, 1213, 1293, 1245, 1214, 1294,
     1246, 1215, 1295, 1247, 1265, 1345, 1262, 1266, 1346, 1263, 1267, 1347,
     1303, 1269, 1349, 1309, 1270, 1350, 1310, 1271, 1351, 1311, 1277, 1357,
     1326, 1278, 1358, 1327, 1279, 1359, 1363, 1333, 1421, 1365, 1334, 1422,
     1366, 1335, 1423, 1367]
  , [     1341, 1473, 1373, 1342, 1474, 1374, 1343, 1475, 1375, 1393, 1477, 1390,
     1394, 1478, 1391, 1395, 1479, 1439, 1397, 1485, 1454, 1398, 1486, 1455,
     1399, 1487, 1491, 1405, 1797, 1493, 1406, 1798, 1494, 1407, 1799, 1495,
     1469, 1805, 1501, 1470, 1806, 1502, 1471, 1807, 1503, 1521, 1857, 1518,
     1522, 1858, 1519, 1523, 1859, 1815, 1525, 1861, 1821, 1526, 1862, 1822,
     1527, 1863, 1823, 1533]
  , [     1869, 1838, 1534, 1870, 1839, 1535, 1871, 1875, 1845, 1933, 1877, 1846,
     1934, 1878, 1847, 1935, 1879, 1853, 1985, 1885, 1854, 1986, 1886, 1855,
     1987, 1887, 1905, 1989, 1902, 1906, 1990, 1903, 1907, 1991, 1951, 1909,
     1997, 1966, 1910, 1998, 1967, 1911, 1999, 2003, 1917]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 429,
    maskSum lsU (getMask i) = i + 42 := by decide

theorem M_ok : ∀ i ∈ Finset.range 429,
    maskSum lsU (getMask i) = i + 42 := by
  intro i hi
  have hi' : i < 429 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 42 ≤ n → n ≤ 470 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 42), ?_⟩
  have h := M_ok (n - 42) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 42 ≤ n → n + 42 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 42 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 42 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (42 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3691925
