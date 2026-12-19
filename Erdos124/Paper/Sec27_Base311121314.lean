import Erdos124.Paper.Sec27_Extend

/-!
# One base seed, infinitely many tuples: `D₀ = {3, 11, 12, 13, 14}`, `k = 1`

This file instantiates `Erdos124.Paper.Extend.erdos124_of_base_k` for the base
`D₀ = {3, 11, 12, 13, 14}` and the cutoff `k = 1` at the cap `Y = 16777216`.  The seed certificate is a
mask table with `299` entries for the `11` smallest labels of the row; the remaining
`28` labels are absorbed by the chain lemma `Erdos124.interval_propagation` (checked
once by `decide`).

The result is Erdős 124 for `k = 1` for **every** tuple `D ⊇ D₀` (all elements `≥ 3`)
with `σ(D) > 1` and `Y · (σ(D) − 1) ≥ B_D + 2·153 − 1`; no condition is imposed on the
extra rows of `D`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Base311121314

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.Extend

/-- The base tuple. -/
def D₀ : Finset ℕ := {3, 11, 12, 13, 14}

/-- The cap. -/
def Y : ℕ := 16777216

/-- The edge of the seed interval. -/
def E : ℕ := 153

/-- The mask-table labels. -/
def lsU : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (11, 1), (12, 1), (13, 1),
   (14, 1), (3, 3), (3, 4), (11, 2), (12, 2),
   (13, 2)]

/-- The full label row below `Y`. -/
def lsAll : List (ℕ × ℕ) :=
  [   (3, 1), (3, 2), (11, 1), (12, 1), (13, 1),
   (14, 1), (3, 3), (3, 4), (11, 2), (12, 2),
   (13, 2), (14, 2), (3, 5), (3, 6), (11, 3),
   (12, 3), (3, 7), (13, 3), (14, 3), (3, 8),
   (11, 4), (3, 9), (12, 4), (13, 4), (14, 4),
   (3, 10), (11, 5), (3, 11), (12, 5), (13, 5),
   (3, 12), (14, 5), (3, 13), (11, 6), (12, 6),
   (3, 14), (13, 6), (14, 6), (3, 15)]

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

theorem capU : ∑ q ∈ lsU.toFinset, labelWeight q = 451 + 153 := by decide

set_option maxRecDepth 400000 in
def M : List (List ℕ) :=
  [ [     222, 238, 246, 223, 239, 247, 251, 285, 253, 309, 313, 337,
     353, 286, 254, 310, 287, 255, 311, 315, 339, 317, 341, 345,
     361, 369, 527, 318, 342, 346, 319, 343, 347, 363, 349, 365,
     373, 377, 566, 543, 350, 366, 374, 351, 367, 375, 379, 617,
     381, 384, 574, 598, 385, 575, 382, 603, 619, 383, 386, 629,
     388, 387, 400, 389]
  , [     393, 401, 417, 623, 631, 390, 394, 402, 391, 395, 403, 397,
     405, 409, 425, 433, 639, 398, 406, 410, 399, 407, 411, 427,
     413, 429, 437, 441, 465, 481, 414, 430, 438, 415, 431, 439,
     443, 467, 445, 469, 473, 489, 497, 655, 446, 470, 474, 447,
     471, 475, 491, 477, 493, 501, 505, 694, 671, 478, 494, 502,
     479, 495, 503, 507]
  , [     745, 509, 1174, 702, 726, 730, 703, 510, 731, 747, 511, 749,
     757, 761, 817, 1198, 734, 750, 758, 735, 751, 759, 763, 797,
     765, 821, 825, 849, 865, 798, 766, 822, 799, 767, 823, 827,
     851, 829, 853, 857, 873, 881, 1262, 830, 854, 858, 831, 855,
     859, 875, 861, 877, 885, 889, 1310, 1278, 862, 878, 886, 863,
     879, 887, 891, 1365]
  , [     893, 896, 1393, 1551, 897, 1366, 894, 1343, 1367, 895, 898, 1373,
     900, 899, 912, 901, 905, 913, 929, 1398, 1375, 902, 906, 914,
     903, 907, 915, 909, 917, 921, 937, 945, 1627, 910, 918, 922,
     911, 919, 923, 939, 925, 941, 949, 953, 977, 993, 926, 942,
     950, 927, 943, 951, 955, 979, 957, 981, 985, 1001, 1009, 1430,
     958, 982, 986, 959]
  , [     983, 987, 1003, 989, 1005, 1013, 1017, 1438, 1454, 990, 1006, 1014,
     991, 1007, 1015, 1019, 1493, 1021, 1513, 1521, 1679, 1470, 1494, 1022,
     1471, 1495, 1023, 1515, 1501, 1517, 1525, 1529, 1718, 1695, 1502, 1518,
     1526, 1503, 1519, 1527, 1531, 1769, 1533]
  ]

def getMask (i : ℕ) : ℕ := (M.getD (i / 64) []).getD (i % 64) 0

set_option maxRecDepth 400000 in
theorem M_ok_0 : ∀ i ∈ Finset.Ico 0 299,
    maskSum lsU (getMask i) = i + 153 := by decide

theorem M_ok : ∀ i ∈ Finset.range 299,
    maskSum lsU (getMask i) = i + 153 := by
  intro i hi
  have hi' : i < 299 := Finset.mem_range.mp hi
  · exact M_ok_0 i (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)

theorem tab : ∀ n, 153 ≤ n → n ≤ 451 → ∃ m, maskSum lsU m = n := by
  intro n h1 h2
  refine ⟨getMask (n - 153), ?_⟩
  have h := M_ok (n - 153) (Finset.mem_range.mpr (by omega))
  omega

theorem coverU : ∀ n, 153 ≤ n → n + 153 ≤ ∑ q ∈ lsU.toFinset, labelWeight q →
    ∃ u ⊆ lsU.toFinset, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable_finset lsU_nodup capU rfl tab

theorem chain : ∀ p ∈ labelsBelow D₀ 1 Y \ lsU.toFinset, labelWeight p + 2 * 153 ≤
    (∑ q ∈ (labelsBelow D₀ 1 Y).filter (fun q ↦ labelWeight q < labelWeight p),
      labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

theorem gap : Y + 2 * 153 ≤ (∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q) + 1 := by
  rw [labelsBelow_eq]; decide

/-- **Erdős 124 (`k = 1`) for every supercritical tuple containing `D₀`.** -/
theorem erdos124_of_contains {D : Finset ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hsub : D₀ ⊆ D)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hW : (∑ d ∈ D, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (153 : ℚ) - 1 ≤
      (16777216 : ℚ) * ((∑ d ∈ D, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine erdos124_of_base_k (D₀ := D₀) (Y := Y) (E := E) (k := 1) (U₀ := lsU.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) hsub D₀_nonempty (by decide)
    U₀_sub coverU chain gap hσ hW

end Erdos124.Paper.Base311121314
