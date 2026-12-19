import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 8, 11, 15, 16}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 8, 11, 15, 16}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `409` entries for the `11` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·86 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base38111516

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 8, 11, 15, 16}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 86

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (11, 1), (15, 1),
   (16, 1), (3, 3), (8, 2), (3, 4), (11, 2),
   (15, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (8, 1), (3, 2), (11, 1), (15, 1),
   (16, 1), (3, 3), (8, 2), (3, 4), (11, 2),
   (15, 2), (3, 5), (16, 2), (8, 3), (3, 6),
   (11, 3), (3, 7), (15, 3), (8, 4), (16, 3),
   (3, 8), (11, 4), (3, 9), (8, 5), (15, 4),
   (3, 10), (16, 4), (11, 5), (3, 11), (8, 6),
   (3, 12), (15, 5), (16, 5), (3, 13), (11, 6),
   (8, 7), (3, 14), (15, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 494 + 86 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     126, 141, 148, 127, 147, 149, 142, 153, 169, 143, 150, 166,
     154, 151, 167, 155, 157, 173, 180, 201, 179, 158, 174, 185,
     159, 175, 182, 203, 186, 183, 228, 187, 189, 206, 217, 233,
     207, 190, 230, 218, 191, 231, 219, 221, 237, 244, 311, 243,
     222, 238, 249, 223, 239, 246, 318, 250, 247, 319, 251, 253,
     349, 365, 372, 526]
  , [     254, 350, 366, 255, 351, 367, 374, 389, 378, 375, 400, 379,
     381, 401, 394, 391, 569, 382, 397, 404, 383, 403, 405, 398,
     409, 425, 399, 406, 422, 410, 407, 423, 411, 413, 429, 436,
     457, 435, 414, 430, 441, 415, 431, 438, 459, 442, 439, 484,
     443, 445, 462, 473, 489, 463, 446, 486, 474, 447, 487, 475,
     477, 493, 500, 654]
  , [     499, 478, 494, 505, 479, 495, 502, 679, 506, 503, 685, 507,
     509, 691, 670, 686, 697, 510, 687, 694, 511, 698, 695, 740,
     699, 701, 718, 729, 745, 719, 702, 742, 730, 703, 743, 731,
     733, 749, 756, 823, 755, 734, 750, 761, 735, 751, 758, 830,
     762, 759, 831, 763, 765, 861, 877, 884, 1081, 766, 862, 878,
     767, 863, 879, 886]
  , [     901, 890, 887, 912, 891, 893, 913, 906, 903, 1087, 894, 909,
     916, 895, 915, 917, 910, 921, 937, 911, 918, 934, 922, 919,
     935, 923, 925, 941, 948, 969, 947, 926, 942, 953, 927, 943,
     950, 971, 954, 951, 996, 955, 957, 974, 985, 1001, 975, 958,
     998, 986, 959, 999, 987, 989, 1005, 1012, 1209, 1011, 990, 1006,
     1017, 991, 1007, 1014]
  , [     1211, 1018, 1015, 1241, 1019, 1021, 1214, 1254, 1242, 1215, 1022, 1243,
     1245, 1023, 1268, 1335, 1267, 1246, 1262, 1273, 1247, 1263, 1270, 1342,
     1274, 1271, 1343, 1275, 1277, 1373, 1389, 1396, 1550, 1278, 1374, 1390,
     1279, 1375, 1391, 1398, 1413, 1402, 1399, 1424, 1403, 1405, 1425, 1418,
     1415, 1593, 1406, 1421, 1428, 1407, 1427, 1429, 1422, 1433, 1449, 1423,
     1430, 1446, 1434, 1431]
  , [     1447, 1435, 1437, 1453, 1460, 1481, 1459, 1438, 1454, 1465, 1439, 1455,
     1462, 1483, 1466, 1463, 1508, 1467, 1469, 1486, 1497, 1513, 1487, 1470,
     1510, 1498, 1471, 1511, 1499, 1501, 1517, 1524, 1678, 1523, 1502, 1518,
     1529, 1503, 1519, 1526, 1703, 1530, 1527, 1709, 1531, 1533, 1715, 1694,
     1710, 1721, 1534, 1711, 1718, 1535, 1722, 1719, 1764, 1723, 1725, 1742,
     1753, 1769, 1743, 1726]
  , [     1766, 1754, 1727, 1767, 1755, 1757, 1773, 1780, 1847, 1779, 1758, 1774,
     1785, 1759, 1775, 1782, 1854, 1786, 1783, 1855, 1787, 1789, 1885, 1901,
     1908]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 409,
    maskSum lsU (getMask i) = i + 86 := by decide

theorem M_ok : ∀ i ∈ Finset.range 409,
    maskSum lsU (getMask i) = i + 86 := by
  intro i hi
  have hi' : i < 409 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 86 ≤ n → n ≤ 494 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 86), ?_⟩
  have h := M_ok (n - 86) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 86 ≤ n → n + 86 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 86 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 86 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (86 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base38111516
