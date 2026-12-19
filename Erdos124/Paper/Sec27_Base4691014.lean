import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {4, 6, 9, 10, 14}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {4, 6, 9, 10, 14}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `259` entries for the `11` smallest labels of the row; the remaining
`29` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·139 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base4691014

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {4, 6, 9, 10, 14}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 139

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (9, 1), (10, 1), (14, 1),
   (4, 2), (6, 2), (4, 3), (9, 2), (10, 2),
   (14, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (4, 1), (6, 1), (9, 1), (10, 1), (14, 1),
   (4, 2), (6, 2), (4, 3), (9, 2), (10, 2),
   (14, 2), (6, 3), (4, 4), (9, 3), (10, 3),
   (4, 5), (6, 4), (14, 3), (4, 6), (9, 4),
   (6, 5), (10, 4), (4, 7), (14, 4), (6, 6),
   (9, 5), (4, 8), (10, 5), (4, 9), (6, 7),
   (9, 6), (14, 5), (10, 6), (4, 10), (6, 8),
   (4, 11), (9, 7), (14, 6), (10, 7), (6, 9)]

theorem D₀_ge : ∀ d ∈ D₀, 2 ≤ d := by decide

theorem D₀_nonempty : D₀.Nonempty := by decide

theorem pow_ge : ∀ d ∈ D₀, Y ≤ d ^ 12 := by decide

theorem bound_Y : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < Y → p.2 < 12 := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ 12 ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := D₀_ge p.1 h1; omega) (by omega)
  have := pow_ge p.1 h1
  unfold labelWeight at h3
  omega

theorem labelsBelow_Y : labelsBelow D₀ 1 Y =
    (D₀ ×ˢ Finset.range 12).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < Y) :=
  labelsBelow_eq_of_range bound_Y (by decide)

theorem labelsBelow_eq : labelsBelow D₀ 1 Y = lsAll.toFinset := by
  rw [labelsBelow_Y]; decide

theorem U₀_sub : lsU.toFinset ⊆ labelsBelow D₀ 1 Y := by
  rw [labelsBelow_eq]; decide

theorem lsU_nodup : lsU.Nodup := by decide

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 397 + 139 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     222, 243, 238, 334, 223, 249, 239, 250, 346, 358, 247, 251,
     347, 359, 253, 349, 254, 350, 371, 366, 255, 351, 377, 367,
     378, 391, 395, 375, 379, 397, 403, 381, 419, 382, 409, 399,
     410, 383, 426, 407, 411, 423, 427, 413, 647, 414, 435, 430,
     450, 415, 441, 431, 442, 665, 655, 439, 443, 454, 458, 445,
     465, 446, 459, 1026]
  , [     482, 447, 467, 462, 483, 469, 473, 463, 474, 486, 490, 471,
     475, 487, 491, 477, 702, 478, 499, 494, 703, 479, 505, 495,
     506, 729, 719, 503, 507, 746, 727, 509, 743, 510, 733, 1090,
     734, 511, 750, 846, 735, 761, 751, 762, 858, 870, 759, 763,
     859, 871, 765, 861, 766, 862, 883, 878, 767, 863, 889, 879,
     890, 903, 907, 887]
  , [     891, 909, 915, 893, 931, 894, 921, 911, 922, 895, 938, 919,
     923, 935, 939, 925, 1165, 926, 947, 942, 962, 927, 953, 943,
     954, 1194, 1175, 951, 955, 966, 970, 957, 977, 958, 971, 1218,
     994, 959, 979, 974, 995, 981, 985, 975, 986, 998, 1002, 983,
     987, 999, 1003, 989, 1215, 990, 1011, 1006, 1237, 991, 1017, 1007,
     1018, 1258, 1239, 1015]
  , [     1019, 1259, 1245, 1021, 1246, 1022, 1262, 1358, 1247, 1023, 1263, 1274,
     1370, 1382, 1271, 1275, 1371, 1383, 1277, 1373, 1278, 1374, 1395, 1390,
     1279, 1375, 1401, 1391, 1402, 1415, 1419, 1399, 1403, 1421, 1427, 1405,
     1443, 1406, 1433, 1423, 1434, 1407, 1450, 1431, 1435, 1447, 1451, 1437,
     1671, 1438, 1459, 1454, 1474, 1439, 1465, 1455, 1466, 1689, 1679, 1463,
     1467, 1478, 1482, 1469]
  , [     1489, 1470, 1483]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 259,
    maskSum lsU (getMask i) = i + 139 := by decide

theorem M_ok : ∀ i ∈ Finset.range 259,
    maskSum lsU (getMask i) = i + 139 := by
  intro i hi
  have hi' : i < 259 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 139 ≤ n → n ≤ 397 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 139), ?_⟩
  have h := M_ok (n - 139) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 139 ≤ n → n + 139 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 139 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 139 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (139 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base4691014
