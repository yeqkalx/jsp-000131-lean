import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 9, 22, 25}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 9, 22, 25}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `426` entries for the `11` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·45 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3692225

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 9, 22, 25}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 45

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (22, 1),
   (25, 1), (3, 3), (6, 2), (3, 4), (9, 2),
   (6, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (22, 1),
   (25, 1), (3, 3), (6, 2), (3, 4), (9, 2),
   (6, 3), (3, 5), (22, 2), (25, 2), (3, 6),
   (9, 3), (6, 4), (3, 7), (3, 8), (9, 4),
   (6, 5), (22, 3), (25, 3), (3, 9), (6, 6),
   (3, 10), (9, 5), (3, 11), (22, 4), (6, 7),
   (25, 4), (3, 12), (9, 6), (3, 13), (6, 8),
   (3, 14), (9, 7), (22, 5), (25, 5), (6, 9),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 470 + 45 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     71, 30, 48, 77, 31, 49, 78, 47, 50, 79, 82, 51,
     141, 83, 53, 142, 85, 54, 143, 86, 55, 193, 87, 61,
     194, 93, 62, 195, 94, 63, 197, 95, 113, 198, 111, 114,
     199, 158, 115, 205, 159, 117, 206, 175, 118, 207, 210, 119,
     261, 211, 125, 262, 213, 126, 263, 214, 127, 269, 215, 189,
     270, 221, 190, 271]
  , [     222, 191, 321, 223, 241, 322, 239, 242, 323, 278, 243, 325,
     279, 245, 326, 285, 246, 327, 286, 247, 333, 287, 253, 334,
     303, 254, 335, 338, 255, 397, 339, 309, 398, 341, 310, 399,
     342, 311, 449, 343, 317, 450, 349, 318, 451, 350, 319, 453,
     351, 369, 454, 367, 370, 455, 414, 371, 461, 415, 373, 462,
     431, 374, 463, 466]
  , [     375, 773, 467, 381, 774, 469, 382, 775, 470, 383, 781, 471,
     445, 782, 477, 446, 783, 478, 447, 833, 479, 497, 834, 495,
     498, 835, 790, 499, 837, 791, 501, 838, 797, 502, 839, 798,
     503, 845, 799, 509, 846, 815, 510, 847, 850, 511, 909, 851,
     821, 910, 853, 822, 911, 854, 823, 961, 855, 829, 962, 861,
     830, 963, 862, 831]
  , [     965, 863, 881, 966, 879, 882, 967, 926, 883, 973, 927, 885,
     974, 943, 886, 975, 978, 887, 1093, 979, 893, 1094, 981, 894,
     1095, 982, 895, 1101, 983, 957, 1102, 989, 958, 1103, 990, 959,
     1165, 991, 1009, 1166, 1007, 1010, 1167, 1110, 1011, 1217, 1111, 1013,
     1218, 1117, 1014, 1219, 1118, 1015, 1221, 1119, 1021, 1222, 1135, 1022,
     1223, 1182, 1023, 1229]
  , [     1183, 1141, 1230, 1199, 1142, 1231, 1234, 1143, 1285, 1235, 1149, 1286,
     1237, 1150, 1287, 1238, 1151, 1293, 1239, 1213, 1294, 1245, 1214, 1295,
     1246, 1215, 1345, 1247, 1265, 1346, 1263, 1266, 1347, 1302, 1267, 1349,
     1303, 1269, 1350, 1309, 1270, 1351, 1310, 1271, 1357, 1311, 1277, 1358,
     1327, 1278, 1359, 1362, 1279, 1421, 1363, 1333, 1422, 1365, 1334, 1423,
     1366, 1335, 1473, 1367]
  , [     1341, 1474, 1373, 1342, 1475, 1374, 1343, 1477, 1375, 1393, 1478, 1391,
     1394, 1479, 1438, 1395, 1485, 1439, 1397, 1486, 1455, 1398, 1487, 1490,
     1399, 1797, 1491, 1405, 1798, 1493, 1406, 1799, 1494, 1407, 1805, 1495,
     1469, 1806, 1501, 1470, 1807, 1502, 1471, 1857, 1503, 1521, 1858, 1519,
     1522, 1859, 1814, 1523, 1861, 1815, 1525, 1862, 1821, 1526, 1863, 1822,
     1527, 1869, 1823, 1533]
  , [     1870, 1839, 1534, 1871, 1874, 1535, 1933, 1875, 1845, 1934, 1877, 1846,
     1935, 1878, 1847, 1985, 1879, 1853, 1986, 1885, 1854, 1987, 1886, 1855,
     1989, 1887, 1905, 1990, 1903, 1906, 1991, 1950, 1907, 1997, 1951, 1909,
     1998, 1967, 1910, 1999, 2002, 1911]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 426,
    maskSum lsU (getMask i) = i + 45 := by decide

theorem M_ok : ∀ i ∈ Finset.range 426,
    maskSum lsU (getMask i) = i + 45 := by
  intro i hi
  have hi' : i < 426 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 45 ≤ n → n ≤ 470 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 45), ?_⟩
  have h := M_ok (n - 45) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 45 ≤ n → n + 45 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 45 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 45 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (45 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3692225
