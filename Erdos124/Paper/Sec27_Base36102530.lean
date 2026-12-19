import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 10, 25, 30}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 10, 25, 30}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `424` entries for the `11` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·60 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base36102530

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 10, 25, 30}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 60

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (10, 1), (25, 1),
   (3, 3), (30, 1), (6, 2), (3, 4), (10, 2),
   (6, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (10, 1), (25, 1),
   (3, 3), (30, 1), (6, 2), (3, 4), (10, 2),
   (6, 3), (3, 5), (25, 2), (3, 6), (30, 2),
   (10, 3), (6, 4), (3, 7), (3, 8), (6, 5),
   (10, 4), (25, 3), (3, 9), (30, 3), (6, 6),
   (3, 10), (10, 5), (3, 11), (6, 7), (25, 4),
   (3, 12), (30, 4), (10, 6), (3, 13), (6, 8),
   (3, 14), (25, 5), (10, 7), (6, 9), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 483 + 60 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     97, 51, 56, 98, 53, 57, 99, 54, 58, 101, 55, 59,
     102, 87, 61, 103, 107, 62, 166, 109, 63, 167, 110, 95,
     199, 111, 158, 258, 114, 159, 259, 115, 120, 224, 117, 121,
     225, 118, 122, 226, 119, 123, 227, 182, 125, 229, 183, 126,
     230, 215, 127, 231, 235, 190, 290, 237, 191, 291, 238, 223,
     293, 239, 282, 294]
  , [     242, 283, 295, 243, 248, 327, 245, 249, 390, 246, 250, 391,
     247, 251, 352, 306, 253, 353, 307, 254, 354, 309, 255, 355,
     310, 314, 357, 311, 315, 358, 343, 317, 359, 363, 318, 422,
     365, 319, 423, 366, 351, 455, 367, 414, 570, 370, 415, 571,
     371, 376, 480, 373, 377, 481, 374, 378, 482, 375, 379, 483,
     438, 381, 485, 439]
  , [     382, 486, 471, 383, 487, 491, 446, 633, 493, 447, 634, 494,
     479, 635, 495, 694, 637, 498, 695, 638, 499, 504, 639, 501,
     505, 702, 502, 506, 703, 503, 507, 735, 805, 509, 794, 806,
     510, 795, 807, 511, 760, 839, 757, 761, 902, 758, 762, 903,
     759, 763, 864, 818, 765, 865, 819, 766, 866, 821, 767, 867,
     822, 826, 869, 823]
  , [     827, 870, 855, 829, 871, 875, 830, 934, 877, 831, 935, 878,
     863, 967, 879, 926, 1070, 882, 927, 1071, 883, 888, 992, 885,
     889, 993, 886, 890, 994, 887, 891, 995, 950, 893, 997, 951,
     894, 998, 983, 895, 999, 1003, 958, 1133, 1005, 959, 1134, 1006,
     991, 1135, 1007, 1282, 1138, 1010, 1283, 1139, 1011, 1016, 1141, 1013,
     1017, 1142, 1014, 1018]
  , [     1143, 1015, 1019, 1206, 1149, 1021, 1207, 1150, 1022, 1239, 1151, 1023,
     1259, 1214, 1314, 1261, 1215, 1315, 1262, 1247, 1317, 1263, 1306, 1318,
     1266, 1307, 1319, 1267, 1272, 1351, 1269, 1273, 1414, 1270, 1274, 1415,
     1271, 1275, 1376, 1330, 1277, 1377, 1331, 1278, 1378, 1333, 1279, 1379,
     1334, 1338, 1381, 1335, 1339, 1382, 1367, 1341, 1383, 1387, 1342, 1446,
     1389, 1343, 1447, 1390]
  , [     1375, 1479, 1391, 1438, 1594, 1394, 1439, 1595, 1395, 1400, 1504, 1397,
     1401, 1505, 1398, 1402, 1506, 1399, 1403, 1507, 1462, 1405, 1509, 1463,
     1406, 1510, 1495, 1407, 1511, 1515, 1470, 1657, 1517, 1471, 1658, 1518,
     1503, 1659, 1519, 1718, 1661, 1522, 1719, 1662, 1523, 1528, 1663, 1525,
     1529, 1726, 1526, 1530, 1727, 1527, 1531, 1759, 1829, 1533, 1818, 1830,
     1534, 1819, 1831, 1535]
  , [     1784, 1863, 1781, 1785, 1926, 1782, 1786, 1927, 1783, 1787, 1888, 1842,
     1789, 1889, 1843, 1790, 1890, 1845, 1791, 1891, 1846, 1850, 1893, 1847,
     1851, 1894, 1879, 1853, 1895, 1899, 1854, 1958, 1901, 1855, 1959, 1902,
     1887, 1991, 1903, 1950]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 424,
    maskSum lsU (getMask i) = i + 60 := by decide

theorem M_ok : ∀ i ∈ Finset.range 424,
    maskSum lsU (getMask i) = i + 60 := by
  intro i hi
  have hi' : i < 424 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 60 ≤ n → n ≤ 483 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 60), ?_⟩
  have h := M_ok (n - 60) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 60 ≤ n → n + 60 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 60 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 60 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (60 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base36102530
