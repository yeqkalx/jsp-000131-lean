import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 9, 20, 29}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 9, 20, 29}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `424` entries for the `11` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·47 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3692029

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 9, 20, 29}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 47

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (20, 1),
   (3, 3), (29, 1), (6, 2), (3, 4), (9, 2),
   (6, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (20, 1),
   (3, 3), (29, 1), (6, 2), (3, 4), (9, 2),
   (6, 3), (3, 5), (20, 2), (3, 6), (9, 3),
   (29, 2), (6, 4), (3, 7), (3, 8), (9, 4),
   (6, 5), (20, 3), (3, 9), (29, 3), (6, 6),
   (3, 10), (9, 5), (20, 4), (3, 11), (6, 7),
   (3, 12), (9, 6), (29, 4), (3, 13), (6, 8),
   (20, 5), (3, 14), (9, 7), (6, 9), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 470 + 47 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     31, 45, 80, 49, 46, 81, 50, 47, 82, 51, 141, 83,
     53, 142, 85, 54, 143, 86, 55, 161, 87, 61, 162, 93,
     62, 163, 94, 63, 165, 95, 109, 166, 113, 110, 167, 114,
     111, 173, 115, 177, 174, 117, 178, 175, 118, 179, 261, 119,
     181, 262, 125, 182, 263, 126, 183, 269, 127, 189, 270, 221,
     190, 271, 222, 191]
  , [     289, 223, 237, 290, 241, 238, 291, 242, 239, 293, 243, 285,
     294, 245, 286, 295, 246, 287, 301, 247, 305, 302, 253, 306,
     303, 254, 307, 397, 255, 309, 398, 341, 310, 399, 342, 311,
     417, 343, 317, 418, 349, 318, 419, 350, 319, 421, 351, 365,
     422, 369, 366, 423, 370, 367, 429, 371, 433, 430, 373, 434,
     431, 374, 435, 773]
  , [     375, 437, 774, 381, 438, 775, 382, 439, 781, 383, 445, 782,
     477, 446, 783, 478, 447, 801, 479, 493, 802, 497, 494, 803,
     498, 495, 805, 499, 797, 806, 501, 798, 807, 502, 799, 813,
     503, 817, 814, 509, 818, 815, 510, 819, 909, 511, 821, 910,
     853, 822, 911, 854, 823, 929, 855, 829, 930, 861, 830, 931,
     862, 831, 933, 863]
  , [     877, 934, 881, 878, 935, 882, 879, 941, 883, 945, 942, 885,
     946, 943, 886, 947, 1061, 887, 949, 1062, 893, 950, 1063, 894,
     951, 1069, 895, 957, 1070, 989, 958, 1071, 990, 959, 1165, 991,
     1005, 1166, 1009, 1006, 1167, 1010, 1007, 1185, 1011, 1085, 1186, 1013,
     1086, 1187, 1014, 1087, 1189, 1015, 1133, 1190, 1021, 1134, 1191, 1022,
     1135, 1197, 1023, 1201]
  , [     1198, 1141, 1202, 1199, 1142, 1203, 1285, 1143, 1205, 1286, 1149, 1206,
     1287, 1150, 1207, 1293, 1151, 1213, 1294, 1245, 1214, 1295, 1246, 1215,
     1313, 1247, 1261, 1314, 1265, 1262, 1315, 1266, 1263, 1317, 1267, 1309,
     1318, 1269, 1310, 1319, 1270, 1311, 1325, 1271, 1329, 1326, 1277, 1330,
     1327, 1278, 1331, 1421, 1279, 1333, 1422, 1365, 1334, 1423, 1366, 1335,
     1441, 1367, 1341, 1442]
  , [     1373, 1342, 1443, 1374, 1343, 1445, 1375, 1389, 1446, 1393, 1390, 1447,
     1394, 1391, 1453, 1395, 1457, 1454, 1397, 1458, 1455, 1398, 1459, 1797,
     1399, 1461, 1798, 1405, 1462, 1799, 1406, 1463, 1805, 1407, 1469, 1806,
     1501, 1470, 1807, 1502, 1471, 1825, 1503, 1517, 1826, 1521, 1518, 1827,
     1522, 1519, 1829, 1523, 1821, 1830, 1525, 1822, 1831, 1526, 1823, 1837,
     1527, 1841, 1838, 1533]
  , [     1842, 1839, 1534, 1843, 1933, 1535, 1845, 1934, 1877, 1846, 1935, 1878,
     1847, 1953, 1879, 1853, 1954, 1885, 1854, 1955, 1886, 1855, 1957, 1887,
     1901, 1958, 1905, 1902, 1959, 1906, 1903, 1965, 1907, 1969, 1966, 1909,
     1970, 1967, 1910, 1971]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 424,
    maskSum lsU (getMask i) = i + 47 := by decide

theorem M_ok : ∀ i ∈ Finset.range 424,
    maskSum lsU (getMask i) = i + 47 := by
  intro i hi
  have hi' : i < 424 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 47 ≤ n → n ≤ 470 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 47), ?_⟩
  have h := M_ok (n - 47) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 47 ≤ n → n + 47 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 47 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 47 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (47 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3692029
