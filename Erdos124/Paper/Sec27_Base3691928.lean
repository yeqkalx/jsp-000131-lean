import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 9, 19, 28}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 9, 19, 28}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `426` entries for the `11` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·45 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3691928

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 9, 19, 28}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 45

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (19, 1),
   (3, 3), (28, 1), (6, 2), (3, 4), (9, 2),
   (6, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (19, 1),
   (3, 3), (28, 1), (6, 2), (3, 4), (9, 2),
   (6, 3), (3, 5), (19, 2), (3, 6), (9, 3),
   (28, 2), (6, 4), (3, 7), (3, 8), (9, 4),
   (19, 3), (6, 5), (3, 9), (28, 3), (6, 6),
   (3, 10), (9, 5), (19, 4), (3, 11), (6, 7),
   (3, 12), (9, 6), (28, 4), (3, 13), (6, 8),
   (19, 5), (3, 14), (9, 7), (6, 9), (3, 15)]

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
  [ [     39, 31, 80, 45, 49, 81, 46, 50, 82, 47, 51, 83,
     141, 53, 85, 142, 54, 86, 143, 55, 87, 161, 61, 93,
     162, 62, 94, 163, 63, 95, 165, 109, 113, 166, 110, 114,
     167, 111, 115, 173, 177, 117, 174, 178, 118, 175, 179, 119,
     261, 181, 125, 262, 182, 126, 263, 183, 127, 269, 189, 221,
     270, 190, 222, 271]
  , [     191, 223, 289, 237, 241, 290, 238, 242, 291, 239, 243, 293,
     285, 245, 294, 286, 246, 295, 287, 247, 301, 305, 253, 302,
     306, 254, 303, 307, 255, 397, 309, 341, 398, 310, 342, 399,
     311, 343, 417, 317, 349, 418, 318, 350, 419, 319, 351, 421,
     365, 369, 422, 366, 370, 423, 367, 371, 429, 433, 373, 430,
     434, 374, 431, 435]
  , [     375, 773, 437, 381, 774, 438, 382, 775, 439, 383, 781, 445,
     477, 782, 446, 478, 783, 447, 479, 801, 493, 497, 802, 494,
     498, 803, 495, 499, 805, 797, 501, 806, 798, 502, 807, 799,
     503, 813, 817, 509, 814, 818, 510, 815, 819, 511, 909, 821,
     853, 910, 822, 854, 911, 823, 855, 929, 829, 861, 930, 830,
     862, 931, 831, 863]
  , [     933, 877, 881, 934, 878, 882, 935, 879, 883, 941, 945, 885,
     942, 946, 886, 943, 947, 887, 1061, 949, 893, 1062, 950, 894,
     1063, 951, 895, 1069, 957, 989, 1070, 958, 990, 1071, 959, 991,
     1165, 1005, 1009, 1166, 1006, 1010, 1167, 1007, 1011, 1185, 1085, 1013,
     1186, 1086, 1014, 1187, 1087, 1015, 1189, 1133, 1021, 1190, 1134, 1022,
     1191, 1135, 1023, 1197]
  , [     1201, 1141, 1198, 1202, 1142, 1199, 1203, 1143, 1285, 1205, 1149, 1286,
     1206, 1150, 1287, 1207, 1151, 1293, 1213, 1245, 1294, 1214, 1246, 1295,
     1215, 1247, 1313, 1261, 1265, 1314, 1262, 1266, 1315, 1263, 1267, 1317,
     1309, 1269, 1318, 1310, 1270, 1319, 1311, 1271, 1325, 1329, 1277, 1326,
     1330, 1278, 1327, 1331, 1279, 1421, 1333, 1365, 1422, 1334, 1366, 1423,
     1335, 1367, 1441, 1341]
  , [     1373, 1442, 1342, 1374, 1443, 1343, 1375, 1445, 1389, 1393, 1446, 1390,
     1394, 1447, 1391, 1395, 1453, 1457, 1397, 1454, 1458, 1398, 1455, 1459,
     1399, 1797, 1461, 1405, 1798, 1462, 1406, 1799, 1463, 1407, 1805, 1469,
     1501, 1806, 1470, 1502, 1807, 1471, 1503, 1825, 1517, 1521, 1826, 1518,
     1522, 1827, 1519, 1523, 1829, 1821, 1525, 1830, 1822, 1526, 1831, 1823,
     1527, 1837, 1841, 1533]
  , [     1838, 1842, 1534, 1839, 1843, 1535, 1933, 1845, 1877, 1934, 1846, 1878,
     1935, 1847, 1879, 1953, 1853, 1885, 1954, 1854, 1886, 1955, 1855, 1887,
     1957, 1901, 1905, 1958, 1902, 1906, 1959, 1903, 1907, 1965, 1969, 1909,
     1966, 1970, 1910, 1967, 1971, 1911]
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

end Erdos124.Paper.Base3691928
