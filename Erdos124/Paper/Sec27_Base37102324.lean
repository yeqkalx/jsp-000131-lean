import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 10, 23, 24}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 10, 23, 24}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `465` entries for the `11` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·56 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base37102324

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 10, 23, 24}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 56

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (10, 1), (23, 1),
   (24, 1), (3, 3), (7, 2), (3, 4), (10, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (10, 1), (23, 1),
   (24, 1), (3, 3), (7, 2), (3, 4), (10, 2),
   (3, 5), (7, 3), (23, 2), (24, 2), (3, 6),
   (10, 3), (3, 7), (7, 4), (3, 8), (10, 4),
   (23, 3), (24, 3), (7, 5), (3, 9), (3, 10),
   (10, 5), (7, 6), (3, 11), (23, 4), (24, 4),
   (3, 12), (7, 7), (10, 6), (3, 13), (3, 14),
   (7, 8), (23, 5), (24, 5), (10, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 520 + 56 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     52, 51, 98, 53, 57, 99, 85, 54, 58, 134, 55, 59,
     106, 61, 91, 107, 93, 62, 112, 142, 63, 110, 143, 95,
     111, 114, 147, 116, 115, 153, 117, 121, 150, 154, 118, 122,
     155, 119, 123, 173, 125, 262, 158, 174, 126, 159, 175, 127,
     272, 180, 179, 226, 181, 185, 227, 213, 182, 186, 275, 183,
     187, 234, 189, 219]
  , [     235, 221, 190, 240, 283, 191, 238, 301, 223, 239, 242, 302,
     244, 243, 303, 245, 249, 308, 307, 246, 250, 313, 247, 251,
     310, 253, 390, 311, 315, 254, 317, 347, 255, 349, 318, 368,
     398, 319, 366, 399, 351, 367, 370, 403, 372, 371, 409, 373,
     377, 406, 410, 374, 378, 411, 375, 379, 429, 381, 655, 414,
     430, 382, 415, 431]
  , [     383, 665, 436, 435, 482, 437, 441, 483, 469, 438, 442, 685,
     439, 443, 490, 445, 475, 491, 477, 446, 496, 692, 447, 494,
     693, 479, 495, 498, 694, 500, 499, 695, 501, 505, 701, 731,
     502, 506, 702, 503, 507, 703, 509, 813, 735, 751, 510, 814,
     756, 511, 815, 757, 761, 820, 819, 758, 762, 825, 759, 763,
     822, 765, 902, 823]
  , [     827, 766, 829, 859, 767, 861, 830, 880, 910, 831, 878, 911,
     863, 879, 882, 915, 884, 883, 921, 885, 889, 918, 922, 886,
     890, 923, 887, 891, 941, 893, 1045, 926, 942, 894, 927, 943,
     895, 1047, 948, 947, 994, 949, 953, 995, 981, 950, 954, 1055,
     951, 955, 1002, 957, 987, 1003, 989, 958, 1008, 1109, 959, 1006,
     1158, 991, 1007, 1010]
  , [     1085, 1012, 1011, 1117, 1013, 1017, 1166, 1087, 1014, 1018, 1119, 1015,
     1019, 1171, 1021, 1139, 1177, 1141, 1022, 1174, 1178, 1023, 1146, 1179,
     1143, 1147, 1197, 1149, 1286, 1182, 1198, 1150, 1183, 1199, 1151, 1296,
     1204, 1203, 1250, 1205, 1209, 1251, 1237, 1206, 1210, 1299, 1207, 1211,
     1258, 1213, 1243, 1259, 1245, 1214, 1264, 1307, 1215, 1262, 1325, 1247,
     1263, 1266, 1326, 1268]
  , [     1267, 1327, 1269, 1273, 1332, 1331, 1270, 1274, 1337, 1271, 1275, 1334,
     1277, 1414, 1335, 1339, 1278, 1341, 1371, 1279, 1373, 1342, 1392, 1422,
     1343, 1390, 1423, 1375, 1391, 1394, 1427, 1396, 1395, 1433, 1397, 1401,
     1430, 1434, 1398, 1402, 1435, 1399, 1403, 1453, 1405, 1679, 1438, 1454,
     1406, 1439, 1455, 1407, 1689, 1460, 1459, 1506, 1461, 1465, 1507, 1493,
     1462, 1466, 1709, 1463]
  , [     1467, 1514, 1469, 1499, 1515, 1501, 1470, 1520, 1716, 1471, 1518, 1717,
     1503, 1519, 1522, 1718, 1524, 1523, 1719, 1525, 1529, 1725, 1755, 1526,
     1530, 1726, 1527, 1531, 1727, 1533, 1837, 1759, 1775, 1534, 1838, 1780,
     1535, 1839, 1781, 1785, 1844, 1843, 1782, 1786, 1849, 1783, 1787, 1846,
     1789, 1926, 1847, 1851, 1790, 1853, 1883, 1791, 1885, 1854, 1904, 1934,
     1855, 1902, 1935, 1887]
  , [     1903, 1906, 1939, 1908, 1907, 1945, 1909, 1913, 1942, 1946, 1910, 1914,
     1947, 1911, 1915, 1965, 1917]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 465,
    maskSum lsU (getMask i) = i + 56 := by decide

theorem M_ok : ∀ i ∈ Finset.range 465,
    maskSum lsU (getMask i) = i + 56 := by
  intro i hi
  have hi' : i < 465 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 56 ≤ n → n ≤ 520 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 56), ?_⟩
  have h := M_ok (n - 56) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 56 ≤ n → n + 56 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 56 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 56 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (56 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base37102324
