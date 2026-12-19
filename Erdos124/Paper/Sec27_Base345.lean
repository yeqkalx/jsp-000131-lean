import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 4, 5}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 4, 5}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `443` entries for the `11` smallest labels of the row; the remaining
`25` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·80 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base345

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 4, 5}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 80

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (5, 1), (3, 2), (4, 2),
   (5, 2), (3, 3), (4, 3), (3, 4), (5, 3),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (4, 1), (5, 1), (3, 2), (4, 2),
   (5, 2), (3, 3), (4, 3), (3, 4), (5, 3),
   (3, 5), (4, 4), (5, 4), (3, 6), (4, 5),
   (3, 7), (5, 5), (4, 6), (3, 8), (5, 6),
   (4, 7), (3, 9), (3, 10), (4, 8), (5, 7),
   (3, 11), (4, 9), (5, 8), (3, 12), (4, 10),
   (3, 13), (5, 9), (4, 11), (3, 14), (5, 10),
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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 522 + 80 := by decide

def M0 : List ℕ :=
  [   119, 122, 124, 145, 123, 125, 126, 147, 149, 127,
   262, 192, 151, 154, 156, 194, 155, 157, 158, 197,
   198, 159, 170, 172, 202, 171, 173, 174, 177, 178,
   175, 210, 179, 181, 182, 213, 214, 183, 186, 188,
   218, 187, 189, 190, 221, 222, 191, 303, 223, 234,
   236, 310, 235, 237, 238, 241, 242, 239, 315, 243,
   245, 246, 350, 319]

theorem M0_ok : ∀ i ∈ Finset.range 64,
    maskSum lsU (lgetD M0 i) = i + 80 := by decide

def M1 : List ℕ :=
  [   247, 250, 252, 364, 251, 253, 254, 366, 369, 255,
   367, 540, 371, 373, 374, 396, 581, 375, 378, 380,
   401, 379, 381, 382, 403, 405, 383, 559, 448, 407,
   410, 412, 450, 411, 413, 414, 453, 454, 415, 426,
   428, 458, 427, 429, 430, 433, 434, 431, 466, 435,
   437, 438, 469, 470, 439, 442, 444, 474, 443, 445,
   446, 477, 478, 447]

theorem M1_ok : ∀ i ∈ Finset.range 64,
    maskSum lsU (lgetD M1 i) = i + 144 := by decide

def M2 : List ℕ :=
  [   657, 479, 490, 492, 659, 491, 493, 494, 497, 498,
   495, 668, 499, 501, 502, 670, 709, 503, 506, 508,
   684, 507, 509, 510, 686, 689, 511, 687, 722, 691,
   693, 694, 725, 726, 695, 698, 700, 730, 699, 701,
   702, 733, 734, 703, 815, 735, 746, 748, 822, 747,
   749, 750, 753, 754, 751, 827, 755, 757, 758, 862,
   831, 759, 762, 764]

theorem M2_ok : ∀ i ∈ Finset.range 64,
    maskSum lsU (lgetD M2 i) = i + 208 := by decide

def M3 : List ℕ :=
  [   876, 763, 765, 766, 878, 881, 767, 879, 1055, 883,
   885, 886, 908, 1069, 887, 890, 892, 913, 891, 893,
   894, 915, 917, 895, 1079, 960, 919, 922, 924, 962,
   923, 925, 926, 965, 966, 927, 938, 940, 970, 939,
   941, 942, 945, 946, 943, 978, 947, 949, 950, 981,
   982, 951, 954, 956, 986, 955, 957, 958, 989, 990,
   959, 1286, 991, 1002]

theorem M3_ok : ∀ i ∈ Finset.range 64,
    maskSum lsU (lgetD M3 i) = i + 272 := by decide

def M4 : List ℕ :=
  [   1004, 1180, 1003, 1005, 1006, 1009, 1010, 1007, 1183, 1011,
   1013, 1014, 1195, 1197, 1015, 1018, 1020, 1199, 1019, 1021,
   1022, 1206, 1237, 1023, 1207, 1210, 1212, 1242, 1211, 1213,
   1214, 1245, 1246, 1215, 1327, 1247, 1258, 1260, 1334, 1259,
   1261, 1262, 1265, 1266, 1263, 1339, 1267, 1269, 1270, 1374,
   1343, 1271, 1274, 1276, 1388, 1275, 1277, 1278, 1390, 1393,
   1279, 1391, 1564, 1395]

theorem M4_ok : ∀ i ∈ Finset.range 64,
    maskSum lsU (lgetD M4 i) = i + 336 := by decide

def M5 : List ℕ :=
  [   1397, 1398, 1420, 1605, 1399, 1402, 1404, 1425, 1403, 1405,
   1406, 1427, 1429, 1407, 1583, 1472, 1431, 1434, 1436, 1474,
   1435, 1437, 1438, 1477, 1478, 1439, 1450, 1452, 1482, 1451,
   1453, 1454, 1457, 1458, 1455, 1490, 1459, 1461, 1462, 1493,
   1494, 1463, 1466, 1468, 1498, 1467, 1469, 1470, 1501, 1502,
   1471, 1681, 1503, 1514, 1516, 1683, 1515, 1517, 1518, 1521,
   1522, 1519, 1692, 1523]

theorem M5_ok : ∀ i ∈ Finset.range 64,
    maskSum lsU (lgetD M5 i) = i + 400 := by decide

def M6 : List ℕ :=
  [   1525, 1526, 1694, 1733, 1527, 1530, 1532, 1708, 1531, 1533,
   1534, 1710, 1713, 1535, 1711, 1746, 1715, 1717, 1718, 1749,
   1750, 1719, 1722, 1724, 1754, 1723, 1725, 1726, 1757, 1758,
   1727, 1839, 1759, 1770, 1772, 1846, 1771, 1773, 1774, 1777,
   1778, 1775, 1851, 1779, 1781, 1782, 1886, 1855, 1783, 1786,
   1788, 1900, 1787, 1789, 1790, 1902, 1905, 1791, 1903]

theorem M6_ok : ∀ i ∈ Finset.range 59,
    maskSum lsU (lgetD M6 i) = i + 464 := by decide

theorem tab : ∀ n, 80 ≤ n → n ≤ 522 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  by_cases h0 : n ≤ 143
  · refine ⟨lgetD M0 (n - 80), ?_⟩
    have h := M0_ok (n - 80) (Finset.mem_range.mpr (by omega))
    omega
  by_cases h1 : n ≤ 207
  · refine ⟨lgetD M1 (n - 144), ?_⟩
    have h := M1_ok (n - 144) (Finset.mem_range.mpr (by omega))
    omega
  by_cases h2 : n ≤ 271
  · refine ⟨lgetD M2 (n - 208), ?_⟩
    have h := M2_ok (n - 208) (Finset.mem_range.mpr (by omega))
    omega
  by_cases h3 : n ≤ 335
  · refine ⟨lgetD M3 (n - 272), ?_⟩
    have h := M3_ok (n - 272) (Finset.mem_range.mpr (by omega))
    omega
  by_cases h4 : n ≤ 399
  · refine ⟨lgetD M4 (n - 336), ?_⟩
    have h := M4_ok (n - 336) (Finset.mem_range.mpr (by omega))
    omega
  by_cases h5 : n ≤ 463
  · refine ⟨lgetD M5 (n - 400), ?_⟩
    have h := M5_ok (n - 400) (Finset.mem_range.mpr (by omega))
    omega
  · refine ⟨lgetD M6 (n - 464), ?_⟩
    have h := M6_ok (n - 464) (Finset.mem_range.mpr (by omega))
    omega

theorem coverU : ∀ n, 80 ≤ n → n + 80 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 80 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 80 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (80 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

/-- A concrete instance: `D = {3, 4, 5}`. -/
def D₁ : Finset ℕ := {3, 4, 5}

theorem sigma_D₁ : ∑ d ∈ D₁, (d - 1 : ℚ)⁻¹ = 13 / 12 := by
  unfold D₁; norm_num

theorem B_D₁ : ∑ d ∈ D₁, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 49 / 12 := by
  unfold D₁; norm_num

theorem erdos124_D₁ : ∀ᶠ n in atTop, n ∈ ∑ d ∈ D₁, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_contains (D := D₁) (by decide) (by decide) ?_ ?_
  · rw [sigma_D₁]; norm_num
  · rw [B_D₁, sigma_D₁]; norm_num

end Erdos124.Paper.Base345
