import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 9, 22, 28}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 9, 22, 28}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `423` entries for the `11` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·48 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base3692228

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 9, 22, 28}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 48

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (22, 1),
   (3, 3), (28, 1), (6, 2), (3, 4), (9, 2),
   (6, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (9, 1), (22, 1),
   (3, 3), (28, 1), (6, 2), (3, 4), (9, 2),
   (6, 3), (3, 5), (22, 2), (3, 6), (9, 3),
   (28, 2), (6, 4), (3, 7), (3, 8), (9, 4),
   (6, 5), (22, 3), (3, 9), (28, 3), (6, 6),
   (3, 10), (9, 5), (3, 11), (22, 4), (6, 7),
   (3, 12), (9, 6), (28, 4), (3, 13), (6, 8),
   (3, 14), (9, 7), (22, 5), (6, 9), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 470 + 48 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     45, 31, 80, 46, 49, 81, 47, 50, 82, 141, 51, 83,
     142, 53, 85, 143, 54, 86, 161, 55, 87, 162, 61, 93,
     163, 62, 94, 165, 63, 95, 166, 110, 113, 167, 111, 114,
     173, 159, 115, 174, 177, 117, 175, 178, 118, 261, 179, 119,
     262, 181, 125, 263, 182, 126, 269, 183, 127, 270, 189, 221,
     271, 190, 222, 289]
  , [     191, 223, 290, 238, 241, 291, 239, 242, 293, 279, 243, 294,
     285, 245, 295, 286, 246, 301, 287, 247, 302, 305, 253, 303,
     306, 254, 397, 307, 255, 398, 309, 341, 399, 310, 342, 417,
     311, 343, 418, 317, 349, 419, 318, 350, 421, 319, 351, 422,
     366, 369, 423, 367, 370, 429, 415, 371, 430, 433, 373, 431,
     434, 374, 773, 435]
  , [     375, 774, 437, 381, 775, 438, 382, 781, 439, 383, 782, 445,
     477, 783, 446, 478, 801, 447, 479, 802, 494, 497, 803, 495,
     498, 805, 791, 499, 806, 797, 501, 807, 798, 502, 813, 799,
     503, 814, 817, 509, 815, 818, 510, 909, 819, 511, 910, 821,
     853, 911, 822, 854, 929, 823, 855, 930, 829, 861, 931, 830,
     862, 933, 831, 863]
  , [     934, 878, 881, 935, 879, 882, 941, 927, 883, 942, 945, 885,
     943, 946, 886, 1061, 947, 887, 1062, 949, 893, 1063, 950, 894,
     1069, 951, 895, 1070, 957, 989, 1071, 958, 990, 1165, 959, 991,
     1166, 1006, 1009, 1167, 1007, 1010, 1185, 1079, 1011, 1186, 1085, 1013,
     1187, 1086, 1014, 1189, 1087, 1015, 1190, 1134, 1021, 1191, 1135, 1022,
     1197, 1183, 1023, 1198]
  , [     1201, 1141, 1199, 1202, 1142, 1285, 1203, 1143, 1286, 1205, 1149, 1287,
     1206, 1150, 1293, 1207, 1151, 1294, 1213, 1245, 1295, 1214, 1246, 1313,
     1215, 1247, 1314, 1262, 1265, 1315, 1263, 1266, 1317, 1303, 1267, 1318,
     1309, 1269, 1319, 1310, 1270, 1325, 1311, 1271, 1326, 1329, 1277, 1327,
     1330, 1278, 1421, 1331, 1279, 1422, 1333, 1365, 1423, 1334, 1366, 1441,
     1335, 1367, 1442, 1341]
  , [     1373, 1443, 1342, 1374, 1445, 1343, 1375, 1446, 1390, 1393, 1447, 1391,
     1394, 1453, 1439, 1395, 1454, 1457, 1397, 1455, 1458, 1398, 1797, 1459,
     1399, 1798, 1461, 1405, 1799, 1462, 1406, 1805, 1463, 1407, 1806, 1469,
     1501, 1807, 1470, 1502, 1825, 1471, 1503, 1826, 1518, 1521, 1827, 1519,
     1522, 1829, 1815, 1523, 1830, 1821, 1525, 1831, 1822, 1526, 1837, 1823,
     1527, 1838, 1841, 1533]
  , [     1839, 1842, 1534, 1933, 1843, 1535, 1934, 1845, 1877, 1935, 1846, 1878,
     1953, 1847, 1879, 1954, 1853, 1885, 1955, 1854, 1886, 1957, 1855, 1887,
     1958, 1902, 1905, 1959, 1903, 1906, 1965, 1951, 1907, 1966, 1969, 1909,
     1967, 1970, 1910]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 423,
    maskSum lsU (getMask i) = i + 48 := by decide

theorem M_ok : ∀ i ∈ Finset.range 423,
    maskSum lsU (getMask i) = i + 48 := by
  intro i hi
  have hi' : i < 423 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 48 ≤ n → n ≤ 470 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 48), ?_⟩
  have h := M_ok (n - 48) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 48 ≤ n → n + 48 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 48 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 48 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (48 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base3692228
