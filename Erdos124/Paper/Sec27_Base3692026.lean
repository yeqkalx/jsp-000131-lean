import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 9, 20, 26}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 9, 20, 26}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `427` entries for the `11` smallest labels of the row; the remaining
`30` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·44 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3692026

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 9, 20, 26}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 44

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (20, 1),
   (26, 1), (3, 3), (6, 2), (3, 4), (9, 2),
   (6, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (20, 1),
   (26, 1), (3, 3), (6, 2), (3, 4), (9, 2),
   (6, 3), (3, 5), (20, 2), (26, 2), (3, 6),
   (9, 3), (6, 4), (3, 7), (3, 8), (9, 4),
   (6, 5), (20, 3), (26, 3), (3, 9), (6, 6),
   (3, 10), (9, 5), (20, 4), (3, 11), (6, 7),
   (26, 4), (3, 12), (9, 6), (3, 13), (6, 8),
   (20, 5), (3, 14), (9, 7), (6, 9), (26, 5),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 470 + 44 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     30, 71, 48, 31, 77, 49, 46, 78, 50, 47, 79, 51,
     83, 141, 53, 85, 142, 54, 86, 143, 55, 87, 193, 61,
     93, 194, 62, 94, 195, 63, 95, 197, 113, 110, 198, 114,
     111, 199, 115, 159, 205, 117, 174, 206, 118, 175, 207, 119,
     211, 261, 125, 213, 262, 126, 214, 263, 127, 215, 269, 189,
     221, 270, 190, 222]
  , [     271, 191, 223, 321, 241, 238, 322, 242, 239, 323, 243, 279,
     325, 245, 285, 326, 246, 286, 327, 247, 287, 333, 253, 302,
     334, 254, 303, 335, 255, 339, 397, 309, 341, 398, 310, 342,
     399, 311, 343, 449, 317, 349, 450, 318, 350, 451, 319, 351,
     453, 369, 366, 454, 370, 367, 455, 371, 415, 461, 373, 430,
     462, 374, 431, 463]
  , [     375, 467, 773, 381, 469, 774, 382, 470, 775, 383, 471, 781,
     445, 477, 782, 446, 478, 783, 447, 479, 833, 497, 494, 834,
     498, 495, 835, 499, 791, 837, 501, 797, 838, 502, 798, 839,
     503, 799, 845, 509, 814, 846, 510, 815, 847, 511, 851, 909,
     821, 853, 910, 822, 854, 911, 823, 855, 961, 829, 861, 962,
     830, 862, 963, 831]
  , [     863, 965, 881, 878, 966, 882, 879, 967, 883, 927, 973, 885,
     942, 974, 886, 943, 975, 887, 979, 1093, 893, 981, 1094, 894,
     982, 1095, 895, 983, 1101, 957, 989, 1102, 958, 990, 1103, 959,
     991, 1165, 1009, 1006, 1166, 1010, 1007, 1167, 1011, 1111, 1217, 1013,
     1117, 1218, 1014, 1118, 1219, 1015, 1119, 1221, 1021, 1134, 1222, 1022,
     1135, 1223, 1023, 1183]
  , [     1229, 1141, 1198, 1230, 1142, 1199, 1231, 1143, 1235, 1285, 1149, 1237,
     1286, 1150, 1238, 1287, 1151, 1239, 1293, 1213, 1245, 1294, 1214, 1246,
     1295, 1215, 1247, 1345, 1265, 1262, 1346, 1266, 1263, 1347, 1267, 1303,
     1349, 1269, 1309, 1350, 1270, 1310, 1351, 1271, 1311, 1357, 1277, 1326,
     1358, 1278, 1327, 1359, 1279, 1363, 1421, 1333, 1365, 1422, 1334, 1366,
     1423, 1335, 1367, 1473]
  , [     1341, 1373, 1474, 1342, 1374, 1475, 1343, 1375, 1477, 1393, 1390, 1478,
     1394, 1391, 1479, 1395, 1439, 1485, 1397, 1454, 1486, 1398, 1455, 1487,
     1399, 1491, 1797, 1405, 1493, 1798, 1406, 1494, 1799, 1407, 1495, 1805,
     1469, 1501, 1806, 1470, 1502, 1807, 1471, 1503, 1857, 1521, 1518, 1858,
     1522, 1519, 1859, 1523, 1815, 1861, 1525, 1821, 1862, 1526, 1822, 1863,
     1527, 1823, 1869, 1533]
  , [     1838, 1870, 1534, 1839, 1871, 1535, 1875, 1933, 1845, 1877, 1934, 1846,
     1878, 1935, 1847, 1879, 1985, 1853, 1885, 1986, 1854, 1886, 1987, 1855,
     1887, 1989, 1905, 1902, 1990, 1906, 1903, 1991, 1907, 1951, 1997, 1909,
     1966, 1998, 1910, 1967, 1999, 1911, 2003]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 427,
    maskSum lsU (getMask i) = i + 44 := by decide

theorem M_ok : ∀ i ∈ Finset.range 427,
    maskSum lsU (getMask i) = i + 44 := by
  intro i hi
  have hi' : i < 427 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 44 ≤ n → n ≤ 470 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 44), ?_⟩
  have h := M_ok (n - 44) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 44 ≤ n → n + 44 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 44 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 44 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (44 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3692026
