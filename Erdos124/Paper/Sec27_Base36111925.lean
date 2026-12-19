import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 6, 11, 19, 25}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 6, 11, 19, 25}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `417` entries for the `11` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·69 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base36111925

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 6, 11, 19, 25}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 69

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (11, 1), (19, 1),
   (25, 1), (3, 3), (6, 2), (3, 4), (11, 2),
   (6, 3)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (6, 1), (3, 2), (11, 1), (19, 1),
   (25, 1), (3, 3), (6, 2), (3, 4), (11, 2),
   (6, 3), (3, 5), (19, 2), (25, 2), (3, 6),
   (6, 4), (11, 3), (3, 7), (3, 8), (19, 3),
   (6, 5), (11, 4), (25, 3), (3, 9), (6, 6),
   (3, 10), (19, 4), (11, 5), (3, 11), (6, 7),
   (25, 4), (3, 12), (3, 13), (6, 8), (11, 6),
   (19, 5), (3, 14), (25, 5), (6, 9), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 485 + 69 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     93, 62, 112, 94, 63, 113, 95, 166, 114, 110, 167, 115,
     111, 120, 117, 159, 121, 118, 174, 122, 119, 175, 123, 181,
     216, 125, 182, 217, 126, 183, 218, 127, 267, 219, 189, 269,
     221, 190, 240, 222, 191, 241, 223, 277, 242, 238, 278, 243,
     239, 248, 245, 283, 249, 246, 285, 250, 247, 286, 251, 305,
     287, 253, 306, 302]
  , [     254, 307, 303, 255, 309, 344, 313, 310, 345, 314, 311, 346,
     315, 399, 347, 317, 531, 349, 318, 368, 350, 319, 369, 351,
     422, 370, 366, 423, 371, 367, 376, 373, 415, 377, 374, 430,
     378, 375, 431, 379, 437, 472, 381, 438, 473, 382, 439, 474,
     383, 570, 475, 445, 571, 477, 446, 496, 478, 447, 497, 479,
     606, 498, 494, 607]
  , [     499, 495, 504, 501, 627, 505, 502, 629, 506, 503, 630, 507,
     634, 631, 509, 635, 693, 510, 637, 694, 511, 638, 695, 730,
     639, 779, 731, 701, 781, 733, 702, 752, 734, 703, 753, 735,
     789, 754, 750, 790, 755, 751, 760, 757, 795, 761, 758, 797,
     762, 759, 798, 763, 817, 799, 765, 818, 814, 766, 819, 815,
     767, 821, 856, 825]
  , [     822, 857, 826, 823, 858, 827, 911, 859, 829, 1071, 861, 830,
     880, 862, 831, 881, 863, 934, 882, 878, 935, 883, 879, 888,
     885, 927, 889, 886, 942, 890, 887, 943, 891, 949, 984, 893,
     950, 985, 894, 951, 986, 895, 1198, 987, 957, 1199, 989, 958,
     1008, 990, 959, 1009, 991, 1207, 1010, 1006, 1291, 1011, 1007, 1016,
     1013, 1214, 1017, 1014]
  , [     1215, 1018, 1015, 1301, 1019, 1262, 1302, 1021, 1263, 1272, 1022, 1307,
     1273, 1023, 1309, 1274, 1271, 1310, 1275, 1329, 1311, 1277, 1330, 1326,
     1278, 1331, 1327, 1279, 1333, 1368, 1337, 1334, 1369, 1338, 1335, 1370,
     1339, 1423, 1371, 1341, 1555, 1373, 1342, 1392, 1374, 1343, 1393, 1375,
     1446, 1394, 1390, 1447, 1395, 1391, 1400, 1397, 1439, 1401, 1398, 1454,
     1402, 1399, 1455, 1403]
  , [     1461, 1496, 1405, 1462, 1497, 1406, 1463, 1498, 1407, 1594, 1499, 1469,
     1595, 1501, 1470, 1520, 1502, 1471, 1521, 1503, 1630, 1522, 1518, 1631,
     1523, 1519, 1528, 1525, 1651, 1529, 1526, 1653, 1530, 1527, 1654, 1531,
     1658, 1655, 1533, 1659, 1717, 1534, 1661, 1718, 1535, 1662, 1719, 1754,
     1663, 1803, 1755, 1725, 1805, 1757, 1726, 1776, 1758, 1727, 1777, 1759,
     1813, 1778, 1774, 1814]
  , [     1779, 1775, 1784, 1781, 1819, 1785, 1782, 1821, 1786, 1783, 1822, 1787,
     1841, 1823, 1789, 1842, 1838, 1790, 1843, 1839, 1791, 1845, 1880, 1849,
     1846, 1881, 1850, 1847, 1882, 1851, 1935, 1883, 1853]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 417,
    maskSum lsU (getMask i) = i + 69 := by decide

theorem M_ok : ∀ i ∈ Finset.range 417,
    maskSum lsU (getMask i) = i + 69 := by
  intro i hi
  have hi' : i < 417 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 69 ≤ n → n ≤ 485 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 69), ?_⟩
  have h := M_ok (n - 69) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 69 ≤ n → n + 69 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 69 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 69 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (69 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base36111925
