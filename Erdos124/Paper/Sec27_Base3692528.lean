import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 9, 25, 28}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 9, 25, 28}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `420` entries for the `11` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·51 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3692528

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 9, 25, 28}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 51

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (25, 1),
   (3, 3), (28, 1), (6, 2), (3, 4), (9, 2),
   (6, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (25, 1),
   (3, 3), (28, 1), (6, 2), (3, 4), (9, 2),
   (6, 3), (3, 5), (25, 2), (3, 6), (9, 3),
   (28, 2), (6, 4), (3, 7), (3, 8), (9, 4),
   (6, 5), (25, 3), (3, 9), (28, 3), (6, 6),
   (3, 10), (9, 5), (3, 11), (6, 7), (25, 4),
   (3, 12), (9, 6), (28, 4), (3, 13), (6, 8),
   (3, 14), (9, 7), (25, 5), (6, 9), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 470 + 51 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     46, 31, 80, 47, 49, 81, 141, 50, 82, 142, 51, 83,
     143, 53, 85, 161, 54, 86, 162, 55, 87, 163, 61, 93,
     165, 62, 94, 166, 63, 95, 167, 111, 113, 173, 158, 114,
     174, 159, 115, 175, 177, 117, 261, 178, 118, 262, 179, 119,
     263, 181, 125, 269, 182, 126, 270, 183, 127, 271, 189, 221,
     289, 190, 222, 290]
  , [     191, 223, 291, 239, 241, 293, 278, 242, 294, 279, 243, 295,
     285, 245, 301, 286, 246, 302, 287, 247, 303, 305, 253, 397,
     306, 254, 398, 307, 255, 399, 309, 341, 417, 310, 342, 418,
     311, 343, 419, 317, 349, 421, 318, 350, 422, 319, 351, 423,
     367, 369, 429, 414, 370, 430, 415, 371, 431, 433, 373, 773,
     434, 374, 774, 435]
  , [     375, 775, 437, 381, 781, 438, 382, 782, 439, 383, 783, 445,
     477, 801, 446, 478, 802, 447, 479, 803, 495, 497, 805, 790,
     498, 806, 791, 499, 807, 797, 501, 813, 798, 502, 814, 799,
     503, 815, 817, 509, 909, 818, 510, 910, 819, 511, 911, 821,
     853, 929, 822, 854, 930, 823, 855, 931, 829, 861, 933, 830,
     862, 934, 831, 863]
  , [     935, 879, 881, 941, 926, 882, 942, 927, 883, 943, 945, 885,
     1061, 946, 886, 1062, 947, 887, 1063, 949, 893, 1069, 950, 894,
     1070, 951, 895, 1071, 957, 989, 1165, 958, 990, 1166, 959, 991,
     1167, 1007, 1009, 1185, 1078, 1010, 1186, 1079, 1011, 1187, 1085, 1013,
     1189, 1086, 1014, 1190, 1087, 1015, 1191, 1135, 1021, 1197, 1182, 1022,
     1198, 1183, 1023, 1199]
  , [     1201, 1141, 1285, 1202, 1142, 1286, 1203, 1143, 1287, 1205, 1149, 1293,
     1206, 1150, 1294, 1207, 1151, 1295, 1213, 1245, 1313, 1214, 1246, 1314,
     1215, 1247, 1315, 1263, 1265, 1317, 1302, 1266, 1318, 1303, 1267, 1319,
     1309, 1269, 1325, 1310, 1270, 1326, 1311, 1271, 1327, 1329, 1277, 1421,
     1330, 1278, 1422, 1331, 1279, 1423, 1333, 1365, 1441, 1334, 1366, 1442,
     1335, 1367, 1443, 1341]
  , [     1373, 1445, 1342, 1374, 1446, 1343, 1375, 1447, 1391, 1393, 1453, 1438,
     1394, 1454, 1439, 1395, 1455, 1457, 1397, 1797, 1458, 1398, 1798, 1459,
     1399, 1799, 1461, 1405, 1805, 1462, 1406, 1806, 1463, 1407, 1807, 1469,
     1501, 1825, 1470, 1502, 1826, 1471, 1503, 1827, 1519, 1521, 1829, 1814,
     1522, 1830, 1815, 1523, 1831, 1821, 1525, 1837, 1822, 1526, 1838, 1823,
     1527, 1839, 1841, 1533]
  , [     1933, 1842, 1534, 1934, 1843, 1535, 1935, 1845, 1877, 1953, 1846, 1878,
     1954, 1847, 1879, 1955, 1853, 1885, 1957, 1854, 1886, 1958, 1855, 1887,
     1959, 1903, 1905, 1965, 1950, 1906, 1966, 1951, 1907, 1967, 1969, 1909]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 420,
    maskSum lsU (getMask i) = i + 51 := by decide

theorem M_ok : ∀ i ∈ Finset.range 420,
    maskSum lsU (getMask i) = i + 51 := by
  intro i hi
  have hi' : i < 420 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 51 ≤ n → n ≤ 470 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 51), ?_⟩
  have h := M_ok (n - 51) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 51 ≤ n → n + 51 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 51 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 51 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (51 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3692528
