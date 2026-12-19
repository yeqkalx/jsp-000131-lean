import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 7, 11, 14}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 7, 11, 14}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `438` entries for the `11` smallest labels of the row; the remaining
`24` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·162 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base371114

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 7, 11, 14}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 162

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (11, 1), (14, 1),
   (3, 3), (7, 2), (3, 4), (11, 2), (14, 2),
   (3, 5)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (7, 1), (3, 2), (11, 1), (14, 1),
   (3, 3), (7, 2), (3, 4), (11, 2), (14, 2),
   (3, 5), (7, 3), (3, 6), (11, 3), (3, 7),
   (7, 4), (14, 3), (3, 8), (11, 4), (7, 5),
   (3, 9), (14, 4), (3, 10), (7, 6), (11, 5),
   (3, 11), (3, 12), (14, 5), (7, 7), (3, 13),
   (11, 6), (3, 14), (7, 8), (14, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 599 + 162 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     218, 215, 220, 219, 228, 221, 232, 229, 320, 222, 307, 230,
     223, 234, 231, 236, 235, 324, 237, 243, 248, 245, 238, 249,
     326, 239, 330, 250, 247, 252, 251, 333, 253, 344, 341, 334,
     254, 513, 335, 255, 346, 343, 348, 347, 356, 349, 360, 357,
     521, 350, 387, 358, 351, 362, 359, 364, 363, 401, 365, 371,
     376, 373, 366, 377]
  , [     403, 367, 405, 378, 375, 380, 379, 541, 381, 407, 412, 411,
     382, 413, 424, 383, 551, 414, 555, 422, 415, 426, 423, 428,
     427, 448, 429, 435, 440, 437, 430, 441, 450, 431, 452, 442,
     439, 444, 443, 457, 445, 454, 465, 458, 446, 460, 459, 447,
     461, 467, 472, 469, 462, 473, 603, 463, 605, 474, 471, 476,
     475, 484, 477, 488]
  , [     485, 615, 478, 619, 486, 479, 490, 487, 492, 491, 633, 493,
     499, 504, 501, 494, 505, 635, 495, 637, 506, 503, 508, 507,
     669, 509, 639, 768, 670, 510, 678, 671, 511, 679, 684, 683,
     704, 685, 691, 696, 693, 686, 697, 706, 687, 708, 698, 695,
     700, 699, 713, 701, 710, 721, 714, 702, 716, 715, 703, 717,
     723, 728, 725, 718]
  , [     729, 808, 719, 1175, 730, 727, 732, 731, 740, 733, 744, 741,
     832, 734, 819, 742, 735, 746, 743, 748, 747, 836, 749, 755,
     760, 757, 750, 761, 838, 751, 842, 762, 759, 764, 763, 845,
     765, 856, 853, 846, 766, 1215, 847, 767, 858, 855, 860, 859,
     868, 861, 872, 869, 1239, 862, 899, 870, 863, 874, 871, 876,
     875, 913, 877, 883]
  , [     888, 885, 878, 889, 915, 879, 917, 890, 887, 892, 891, 1350,
     893, 919, 924, 923, 894, 925, 936, 895, 1368, 926, 1358, 934,
     927, 938, 935, 940, 939, 960, 941, 947, 952, 949, 942, 953,
     962, 943, 964, 954, 951, 956, 955, 969, 957, 966, 977, 970,
     958, 972, 971, 959, 973, 979, 984, 981, 974, 985, 1565, 975,
     1431, 986, 983, 988]
  , [     987, 996, 989, 1000, 997, 1579, 990, 1439, 998, 991, 1002, 999,
     1004, 1003, 1459, 1005, 1011, 1016, 1013, 1006, 1017, 1476, 1007, 1463,
     1018, 1015, 1020, 1019, 1478, 1021, 1482, 1470, 1484, 1022, 1471, 1485,
     1023, 1496, 1493, 1486, 1497, 1627, 1487, 1629, 1498, 1495, 1500, 1499,
     1508, 1501, 1512, 1509, 1639, 1502, 1643, 1510, 1503, 1514, 1511, 1516,
     1515, 1657, 1517, 1523]
  , [     1528, 1525, 1518, 1529, 1659, 1519, 1661, 1530, 1527, 1532, 1531, 1693,
     1533, 1663, 1792, 1694, 1534, 1702, 1695, 1535, 1703, 1708, 1707, 1728,
     1709, 1715, 1720, 1717, 1710, 1721, 1730, 1711, 1732, 1722, 1719, 1724,
     1723, 1737, 1725, 1734, 1745, 1738, 1726, 1740, 1739, 1727, 1741, 1747,
     1752, 1749, 1742, 1753, 1832, 1743]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 438,
    maskSum lsU (getMask i) = i + 162 := by decide

theorem M_ok : ∀ i ∈ Finset.range 438,
    maskSum lsU (getMask i) = i + 162 := by
  intro i hi
  have hi' : i < 438 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 162 ≤ n → n ≤ 599 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 162), ?_⟩
  have h := M_ok (n - 162) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 162 ≤ n → n + 162 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 162 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 162 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (162 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base371114
