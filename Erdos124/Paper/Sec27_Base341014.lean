import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 4, 10, 14}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 4, 10, 14}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `373` entries for the `11` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·76 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base341014

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 4, 10, 14}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 76

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (10, 1), (14, 1),
   (4, 2), (3, 3), (4, 3), (3, 4), (10, 2),
   (14, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (3, 2), (10, 1), (14, 1),
   (4, 2), (3, 3), (4, 3), (3, 4), (10, 2),
   (14, 2), (3, 5), (4, 4), (3, 6), (10, 3),
   (4, 5), (3, 7), (14, 3), (4, 6), (3, 8),
   (10, 4), (4, 7), (3, 9), (14, 4), (3, 10),
   (4, 8), (10, 5), (3, 11), (4, 9), (3, 12),
   (14, 5), (10, 6), (4, 10), (3, 13), (4, 11),
   (3, 14), (14, 6), (10, 7), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 448 + 76 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     124, 134, 138, 125, 126, 139, 146, 127, 162, 147, 141, 142,
     152, 164, 143, 150, 154, 166, 151, 155, 167, 156, 178, 172,
     157, 158, 173, 174, 159, 202, 175, 182, 186, 210, 183, 187,
     211, 188, 206, 216, 189, 190, 214, 218, 191, 215, 219, 231,
     220, 242, 236, 221, 222, 237, 238, 223, 344, 239, 246, 250,
     346, 247, 251, 347]
  , [     252, 348, 370, 253, 254, 350, 365, 255, 351, 386, 367, 374,
     378, 574, 375, 379, 575, 380, 390, 394, 381, 382, 395, 402,
     383, 418, 403, 397, 398, 408, 420, 399, 406, 410, 422, 407,
     411, 423, 412, 434, 428, 413, 414, 429, 430, 415, 458, 431,
     438, 442, 466, 439, 443, 467, 444, 462, 472, 445, 446, 470,
     474, 447, 471, 475]
  , [     487, 476, 498, 492, 477, 478, 493, 494, 479, 700, 495, 502,
     506, 702, 503, 507, 703, 508, 731, 743, 509, 510, 748, 733,
     511, 749, 750, 735, 856, 751, 758, 762, 858, 759, 763, 859,
     764, 860, 882, 765, 766, 862, 877, 767, 863, 898, 879, 886,
     890, 1111, 887, 891, 1116, 892, 902, 906, 893, 894, 907, 914,
     895, 930, 915, 909]
  , [     910, 920, 932, 911, 918, 922, 934, 919, 923, 935, 924, 946,
     940, 925, 926, 941, 942, 927, 970, 943, 950, 954, 978, 951,
     955, 979, 956, 974, 984, 957, 958, 982, 986, 959, 983, 987,
     999, 988, 1010, 1004, 989, 990, 1005, 1006, 991, 1214, 1007, 1014,
     1018, 1239, 1015, 1019, 1244, 1020, 1260, 1245, 1021, 1022, 1262, 1247,
     1023, 1263, 1270, 1274]
  , [     1370, 1271, 1275, 1371, 1276, 1372, 1394, 1277, 1278, 1374, 1389, 1279,
     1375, 1410, 1391, 1398, 1402, 1598, 1399, 1403, 1599, 1404, 1414, 1418,
     1405, 1406, 1419, 1426, 1407, 1442, 1427, 1421, 1422, 1432, 1444, 1423,
     1430, 1434, 1446, 1431, 1435, 1447, 1436, 1458, 1452, 1437, 1438, 1453,
     1454, 1439, 1482, 1455, 1462, 1466, 1490, 1463, 1467, 1491, 1468, 1486,
     1496, 1469, 1470, 1494]
  , [     1498, 1471, 1495, 1499, 1511, 1500, 1522, 1516, 1501, 1502, 1517, 1518,
     1503, 1724, 1519, 1526, 1530, 1726, 1527, 1531, 1727, 1532, 1755, 1767,
     1533, 1534, 1772, 1757, 1535, 1773, 1774, 1759, 1880, 1775, 1782, 1786,
     1882, 1783, 1787, 1883, 1788, 1884, 1906, 1789, 1790, 1886, 1901, 1791,
     1887, 1922, 1903, 1910, 1914]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 373,
    maskSum lsU (getMask i) = i + 76 := by decide

theorem M_ok : ∀ i ∈ Finset.range 373,
    maskSum lsU (getMask i) = i + 76 := by
  intro i hi
  have hi' : i < 373 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 76 ≤ n → n ≤ 448 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 76), ?_⟩
  have h := M_ok (n - 76) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 76 ≤ n → n + 76 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 76 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 76 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (76 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

/-- A concrete instance: `D = {3, 4, 10, 14}`. -/
def D₁ : Finset ℕ := {3, 4, 10, 14}

theorem sigma_D₁ : ∑ d ∈ D₁, (d - 1 : ℚ)⁻¹ = 239 / 234 := by
  unfold D₁; norm_num

theorem B_D₁ : ∑ d ∈ D₁, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 1175 / 234 := by
  unfold D₁; norm_num

theorem erdos124_D₁ : ∀ᶠ n in atTop, n ∈ ∑ d ∈ D₁, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_contains (D := D₁) (by decide) (by decide) ?_ ?_
  · rw [sigma_D₁]; norm_num
  · rw [B_D₁, sigma_D₁]; norm_num

end Erdos124.Paper.Base341014
