import Erdos124.Paper.Sec27_Criterion
import Erdos124.Paper.Sec27_Families

/-!
# Section 27: the class of all tuples containing `{3, 4, 5}`

This file proves the `k = 1` case of Erdős 124 for **every** tuple `D` containing `{3, 4, 5}` whose
elements are all `≥ 3`:

* `erdos124_of_contains_345` — `D ⊇ {3, 4, 5}`, cutoff `k = 1`.

Since `{3, 4, 5} ⊆ {3, 4, 5, 6}`, this subsumes the class `D ⊇ {3, 4, 5, 6}` treated in
`Erdos124/Paper/Sec27_Class.lean`.

The proof instantiates `Erdos124.Paper.Criterion.eventually_of_seed_family_capacity` with

| `D₀` | `k` | `Y` | `E` | `W₀` |
| --- | --- | --- | --- | --- |
| `{3, 4, 5}` | `1` | `256` | `80` | `1957` |

* **Seed.**  The labels of `{3, 4, 5}` below the cap `256` are the eleven labels
  `3, 9, 27, 81, 243, 4, 16, 64, 5, 25, 125`, of total `C₀ = 602`.  Their subset sums contain the
  whole interval `[80, 522] = [E, C₀ − E]`; this is certified by a table of bitmask witnesses
  (`fam345M0`, …, `fam345M6`), each chunk verified by `decide`.
* **Gap.**  `256 + 2 · 80 = 416 ≤ 602 + 2`.
* **Margin.**  `σ({3,4,5}) = 13/12 > 1`, and `B + 2E − 1 = 49/12 + 159 = 1957/12 = W₀ (σ − 1)`, so
  the margin holds for every `w ≥ 1957`.  On `[256, 1957)` the capacity is a step function, and the
  only jumps are the label weights `256, 625, 729, 1024` together with the endpoints `256` and
  `1956`; each of these is checked by `decide` after truncating the exponent range.

No `sorry`, `admit`, custom `axiom` or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.ClassC

open Erdos124
open Erdos124.Paper

/-! ## The fixed family `{3, 4, 5}` -/

/-- The fixed family. -/
def D345 : Finset ℕ := {3, 4, 5}

theorem D345_ge : ∀ d ∈ D345, 2 ≤ d := by decide

theorem D345_nonempty : D345.Nonempty := by decide

theorem D345_sigma : ∑ d ∈ D345, (d - 1 : ℚ)⁻¹ = 13 / 12 := by
  unfold D345
  norm_num

theorem D345_B : ∑ d ∈ D345, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 49 / 12 := by
  unfold D345
  norm_num

theorem D345_sigma_gt_one : 1 < ∑ d ∈ D345, (d - 1 : ℚ)⁻¹ := by
  rw [D345_sigma]
  norm_num

/-! ## The seed at the cap `256` -/

/-- The seed labels below the cap `256`.  Bit `i` of a mask selects the `i`-th entry. -/
def fam345Labels : List (ℕ × ℕ) :=
  [(3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (4, 1), (4, 2), (4, 3), (5, 1), (5, 2), (5, 3)]

theorem fam345Labels_nodup : fam345Labels.Nodup := by decide

/-- Every label of weight `< 256` has exponent `< 6`. -/
theorem bound_fam345_seed : ∀ p, p.1 ∈ D345 → 1 ≤ p.2 → labelWeight p < 256 → p.2 < 6 := by
  rintro ⟨a, b⟩ h1 h2 h3
  have hD : a = 3 ∨ a = 4 ∨ a = 5 := by simpa [D345] using h1
  have h3' : a ^ b < 256 := h3
  rcases hD with rfl | rfl | rfl
  · by_contra h
    have hle : 3 ^ 6 ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have heq : 3 ^ 6 = 729 := by decide
    omega
  · by_contra h
    have hle : 4 ^ 6 ≤ 4 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have heq : 4 ^ 6 = 4096 := by decide
    omega
  · by_contra h
    have hle : 5 ^ 6 ≤ 5 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have heq : 5 ^ 6 = 15625 := by decide
    omega

theorem fam345Labels_finset :
    (D345 ×ˢ Finset.range 6).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < 256) =
      fam345Labels.toFinset := by decide

theorem labelsBelow_D345_256 : labelsBelow D345 1 256 = fam345Labels.toFinset :=
  (labelsBelow_eq_of_range bound_fam345_seed (by decide)).trans fam345Labels_finset

theorem fam345_C : ∑ q ∈ fam345Labels.toFinset, labelWeight q = 602 := by decide

/-! ### Witness masks for `[80, 522]`, in chunks of 64 entries -/

def fam345M0 : List ℕ :=
  [163, 8, 418, 193, 9, 40, 264, 225, 41, 194,
   10, 132, 195, 11, 42, 164, 227, 43, 165, 298,
   73, 104, 299, 135, 105, 329, 74, 167, 12, 75,
   106, 13, 44, 107, 229, 45, 198, 14, 363, 199,
   15, 46, 270, 231, 47, 271, 302, 77, 108, 303,
   841, 109, 333, 78, 587, 618, 79, 110, 334, 741,
   111, 335, 366, 875]

theorem fam345M0_ok : ∀ i ∈ Finset.range 64,
    maskSum fam345Labels (lgetD fam345M0 i) = i + 80 := by decide

def fam345M1 : List ℕ :=
  [711, 136, 558, 782, 137, 168, 392, 814, 169, 393,
   138, 1029, 621, 139, 170, 394, 1285, 171, 395, 426,
   201, 232, 427, 878, 233, 457, 202, 1093, 140, 203,
   234, 141, 172, 235, 459, 173, 397, 142, 491, 682,
   143, 174, 398, 907, 175, 399, 430, 205, 236, 431,
   969, 237, 461, 206, 715, 746, 207, 238, 462, 971,
   239, 463, 494, 1003]

theorem fam345M1_ok : ∀ i ∈ Finset.range 64,
    maskSum fam345Labels (lgetD fam345M1 i) = i + 144 := by decide

def fam345M2 : List ℕ :=
  [1217, 495, 686, 910, 1249, 687, 911, 942, 717, 748,
   943, 1066, 749, 973, 718, 1189, 1322, 719, 750, 974,
   1159, 751, 975, 1006, 1191, 1036, 1007, 1130, 1037, 1068,
   1131, 1253, 1069, 1222, 1038, 16, 1223, 1039, 17, 48,
   272, 1071, 49, 273, 18, 1132, 1327, 19, 50, 274,
   1102, 51, 275, 306, 81, 112, 307, 1135, 113, 337,
   82, 1735, 20, 83]

theorem fam345M2_ok : ∀ i ∈ Finset.range 64,
    maskSum fam345Labels (lgetD fam345M2 i) = i + 208 := by decide

def fam345M3 : List ℕ :=
  [114, 21, 52, 115, 339, 53, 277, 22, 371, 562,
   23, 54, 278, 787, 55, 279, 310, 85, 116, 311,
   849, 117, 341, 86, 595, 626, 87, 118, 342, 851,
   119, 343, 374, 883, 1166, 144, 566, 790, 145, 176,
   400, 822, 177, 401, 146, 1260, 629, 147, 178, 402,
   1230, 179, 24, 434, 209, 25, 56, 280, 241, 57,
   210, 26, 148, 211]

theorem fam345M3_ok : ∀ i ∈ Finset.range 64,
    maskSum fam345Labels (lgetD fam345M3 i) = i + 272 := by decide

def fam345M4 : List ℕ :=
  [27, 58, 180, 243, 59, 181, 314, 89, 120, 315,
   151, 121, 345, 90, 183, 28, 91, 122, 29, 60,
   123, 245, 61, 214, 30, 379, 215, 31, 62, 286,
   247, 63, 287, 318, 93, 124, 319, 857, 125, 349,
   94, 603, 634, 95, 126, 350, 757, 127, 351, 382,
   891, 727, 152, 574, 798, 153, 184, 408, 830, 185,
   409, 154, 1045, 637]

theorem fam345M4_ok : ∀ i ∈ Finset.range 64,
    maskSum fam345Labels (lgetD fam345M4 i) = i + 336 := by decide

def fam345M5 : List ℕ :=
  [155, 186, 410, 1301, 187, 411, 442, 217, 248, 443,
   894, 249, 473, 218, 1109, 156, 219, 250, 157, 188,
   251, 475, 189, 413, 158, 507, 698, 159, 190, 414,
   923, 191, 415, 446, 221, 252, 447, 985, 253, 477,
   222, 731, 762, 223, 254, 478, 987, 255, 479, 510,
   1019, 1233, 511, 702, 926, 1265, 703, 927, 958, 733,
   764, 959, 1082, 765]

theorem fam345M5_ok : ∀ i ∈ Finset.range 64,
    maskSum fam345Labels (lgetD fam345M5 i) = i + 400 := by decide

def fam345M6 : List ℕ :=
  [989, 734, 1205, 1338, 735, 766, 990, 1175, 767, 991,
   1022, 1207, 1052, 1023, 1146, 1053, 1084, 1147, 1269, 1085,
   1238, 1054, 1403, 1239, 1055, 1086, 1310, 1271, 1087, 1311,
   1342, 1117, 1148, 1343, 1881, 1149, 1373, 1118, 1627, 1658,
   1119, 1150, 1374, 1781, 1151, 1375, 1406, 1915, 1751, 1176,
   1598, 1822, 1177, 1208, 1432, 1854, 1209, 1433, 1178]

theorem fam345M6_ok : ∀ i ∈ Finset.range 59,
    maskSum fam345Labels (lgetD fam345M6 i) = i + 464 := by decide

theorem fam345_table : ∀ n, 80 ≤ n → n ≤ 522 → ∃ m, maskSum fam345Labels m = n := by
  intro n h1 h2
  by_cases c0 : n < 144
  · refine ⟨lgetD fam345M0 (n - 80), ?_⟩
    have h := fam345M0_ok (n - 80) (Finset.mem_range.mpr (by omega))
    omega
  ·
    by_cases c1 : n < 208
    · refine ⟨lgetD fam345M1 (n - 144), ?_⟩
      have h := fam345M1_ok (n - 144) (Finset.mem_range.mpr (by omega))
      omega
    ·
      by_cases c2 : n < 272
      · refine ⟨lgetD fam345M2 (n - 208), ?_⟩
        have h := fam345M2_ok (n - 208) (Finset.mem_range.mpr (by omega))
        omega
      ·
        by_cases c3 : n < 336
        · refine ⟨lgetD fam345M3 (n - 272), ?_⟩
          have h := fam345M3_ok (n - 272) (Finset.mem_range.mpr (by omega))
          omega
        ·
          by_cases c4 : n < 400
          · refine ⟨lgetD fam345M4 (n - 336), ?_⟩
            have h := fam345M4_ok (n - 336) (Finset.mem_range.mpr (by omega))
            omega
          ·
            by_cases c5 : n < 464
            · refine ⟨lgetD fam345M5 (n - 400), ?_⟩
              have h := fam345M5_ok (n - 400) (Finset.mem_range.mpr (by omega))
              omega
            ·
              by_cases c6 : n < 523
              · refine ⟨lgetD fam345M6 (n - 464), ?_⟩
                have h := fam345M6_ok (n - 464) (Finset.mem_range.mpr (by omega))
                omega
              ·
                omega

/-! ## The seed cover -/

theorem seed_fam345 : ∀ n, 80 ≤ n → n + 80 ≤ ∑ q ∈ labelsBelow D345 1 256, labelWeight q →
    ∃ u ⊆ labelsBelow D345 1 256, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable (k := 1) (Y₁ := 256) (E := 80) (lo := 80) (hi := 522)
    fam345Labels_nodup labelsBelow_D345_256 fam345_C (by decide) fam345_table

/-! ## The margin on `[256, 1957)` -/

/-- Every label of weight `< 1957` has exponent `< 7`. -/
theorem bound_fam345_cap : ∀ p, p.1 ∈ D345 → 1 ≤ p.2 → labelWeight p < 1957 → p.2 < 7 := by
  rintro ⟨a, b⟩ h1 h2 h3
  have hD : a = 3 ∨ a = 4 ∨ a = 5 := by simpa [D345] using h1
  have h3' : a ^ b < 1957 := h3
  rcases hD with rfl | rfl | rfl
  · by_contra h
    have hle : 3 ^ 7 ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have heq : 3 ^ 7 = 2187 := by decide
    omega
  · by_contra h
    have hle : 4 ^ 7 ≤ 4 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have heq : 4 ^ 7 = 16384 := by decide
    omega
  · by_contra h
    have hle : 5 ^ 7 ≤ 5 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have heq : 5 ^ 7 = 78125 := by decide
    omega

/-- The label row below any cap `6 ≤ M ≤ 1957` is described by the exponents `< 7`. -/
theorem labelsBelow_D345_trunc (M : ℕ) (hM₁ : 6 ≤ M) (hM : M ≤ 1957) :
    labelsBelow D345 1 M = (D345 ×ˢ Finset.range 7).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < M) :=
  labelsBelow_eq_of_range (fun p h1 h2 h3 ↦ bound_fam345_cap p h1 h2 (by omega)) (by omega)

theorem cap_256 : ∑ q ∈ labelsBelow D345 1 256, labelWeight q = 602 := by
  rw [labelsBelow_D345_trunc 256 (by decide) (by decide)]
  decide

theorem cap_625 : ∑ q ∈ labelsBelow D345 1 625, labelWeight q = 858 := by
  rw [labelsBelow_D345_trunc 625 (by decide) (by decide)]
  decide

theorem cap_729 : ∑ q ∈ labelsBelow D345 1 729, labelWeight q = 1483 := by
  rw [labelsBelow_D345_trunc 729 (by decide) (by decide)]
  decide

theorem cap_1024 : ∑ q ∈ labelsBelow D345 1 1024, labelWeight q = 2212 := by
  rw [labelsBelow_D345_trunc 1024 (by decide) (by decide)]
  decide

theorem cap_1956 : ∑ q ∈ labelsBelow D345 1 1956, labelWeight q = 3236 := by
  rw [labelsBelow_D345_trunc 1956 (by decide) (by decide)]
  decide

/-- The label weights of `labelsBelow D345 1 1957` which lie in `[256, 1957)`. -/
theorem weights_in_range : ∀ q ∈ labelsBelow D345 1 1957, 256 ≤ labelWeight q →
    labelWeight q < 1957 → labelWeight q ∈ ([256, 625, 729, 1024] : List ℕ) := by
  rw [labelsBelow_D345_trunc 1957 (by decide) le_rfl]
  decide

/-- The margin at the four label weights inside `[256, 1957)`. -/
theorem margin_at_jumps : ∀ w ∈ ([256, 625, 729, 1024] : List ℕ),
    w + 2 * 80 ≤ (∑ q ∈ labelsBelow D345 1 w, labelWeight q) + 1 := by
  intro w hw
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · rw [cap_256]; decide
  · rw [cap_625]; decide
  · rw [cap_729]; decide
  · rw [cap_1024]; decide

/-- The finite part of the margin hypothesis of the criterion. -/
theorem hfin_c345 : ∀ w : ℕ, 256 ≤ w → w < 1957 →
    (w = 256 ∨ w + 1 = 1957 ∨ ∃ q ∈ labelsBelow D345 1 1957, labelWeight q = w) →
    w + 2 * 80 ≤ (∑ q ∈ labelsBelow D345 1 w, labelWeight q) + 1 := by
  intro w hw1 hw2 h
  rcases h with rfl | hw | ⟨q, hq, hqw⟩
  · rw [cap_256]; decide
  · have hw' : w = 1956 := by omega
    rw [hw', cap_1956]; decide
  · have hmem : labelWeight q ∈ ([256, 625, 729, 1024] : List ℕ) :=
      weights_in_range q hq (by omega) (by omega)
    rw [hqw] at hmem
    exact margin_at_jumps w hmem

/-! ## The class theorem -/

theorem gap_c345 : 256 + 2 * 80 ≤ (∑ q ∈ labelsBelow D345 1 256, labelWeight q) + 2 := by
  rw [cap_256]; decide

theorem E_c345 : 80 ≤ ∑ q ∈ labelsBelow D345 1 256, labelWeight q := by
  rw [cap_256]; decide

theorem W0_c345 :
    (∑ d ∈ D345, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (80 : ℚ) - 1 ≤
      (1957 : ℚ) * ((∑ d ∈ D345, (d - 1 : ℚ)⁻¹) - 1) := by
  rw [D345_B, D345_sigma]
  norm_num

/-- **Erdős 124 with cutoff `k = 1` for every `D ⊇ {3, 4, 5}` with all elements `≥ 3`.** -/
theorem erdos124_of_contains_345 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({3, 4, 5} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  Criterion.eventually_of_seed_family_capacity
    (fun d hd ↦ by have := hD d hd; omega) D345_ge hsub D345_nonempty
    1 80 256 1957 E_c345 seed_fam345 gap_c345 D345_sigma_gt_one (by decide) W0_c345 hfin_c345

end Erdos124.Paper.ClassC
