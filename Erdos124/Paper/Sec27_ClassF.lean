import Erdos124.Paper.Sec27_ClassD

/-!
# Section 27, class F: Erdős 124 for six four-element classes of tuples

This file proves the `k = 1` case of Erdős 124 for **six** further infinite classes of tuples.
Every class is a *four-element* minimal tuple, and the class consists of all tuples `D` (with all
elements `≥ 3`) containing it:

| `D₀` | `k` | `Y` | `E` | `W₀` | `J` | `C₀` | seed interval |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `{3, 5, 6, 15}` | `1` | `36` | `23` | `2335` | `8` | `90` | `[23, 67]` |
| `{3, 5, 6, 18}` | `1` | `36` | `23` | `5668` | `8` | `93` | `[23, 70]` |
| `{3, 4, 7, 10}` | `1` | `64` | `19` | `379` | `6` | `125` | `[19, 106]` |
| `{3, 4, 7, 14}` | `1` | `64` | `23` | `651` | `6` | `129` | `[23, 106]` |
| `{3, 5, 7, 10}` | `1` | `81` | `24` | `1873` | `7` | `135` | `[24, 111]` |
| `{3, 6, 7, 8}` | `1` | `64` | `33` | `7351` | `9` | `145` | `[33, 112]` |

All six are instances of the single generic driver
`Erdos124.Paper.ClassD.erdos124_of_seed_data`.

The seed labels number 7 or 8, so the seed cover is discharged with the bitmask-table lemma
`Erdos124.Paper.seed_of_maskTable` (the witness tables are split into chunks of at most 64 entries
so that every `decide` call stays shallow).  The finite margin obligation on `[Y, W₀)` is
discharged by one `decide` over the explicit list of check points, after truncating the exponent
range to `J` (`Erdos124.Paper.ClassD.truncRow`).

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.ClassF

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.ClassD

/-! ## Generic helper: from a subset-form cover to the powerset witness -/

theorem wit_of_subset_cover {Lx : Finset (ℕ × ℕ)} {E : ℕ}
    (hcover : ∀ n, E ≤ n → n + E ≤ ∑ q ∈ Lx, labelWeight q → ∃ u ⊆ Lx, ∑ q ∈ u, labelWeight q = n) :
    ∀ n ∈ Finset.Icc E (∑ q ∈ Lx, labelWeight q - E),
      ∃ u ∈ Lx.powerset, ∑ q ∈ u, labelWeight q = n := by
  intro n hn
  obtain ⟨hn1, hn2⟩ := Finset.mem_Icc.mp hn
  obtain ⟨u, hu, hsum⟩ := hcover n hn1 (by omega)
  exact ⟨u, Finset.mem_powerset.mpr hu, hsum⟩

/-! ## Class 1: `D₀ = {3, 5, 6, 15}`, `Y = 36`, `E = 23`, `W₀ = 2335`, `J = 8` -/

def D35615 : Finset ℕ := {3, 5, 6, 15}

def ls35615 : List (ℕ × ℕ) := [(3, 1), (3, 2), (3, 3), (5, 1), (5, 2), (6, 1), (15, 1)]

def pts35615 : List ℕ := [36, 81, 125, 216, 225, 243, 625, 729, 1296, 2187, 2334]

theorem D35615_ge : ∀ d ∈ D35615, 2 ≤ d := by decide

theorem D35615_nonempty : D35615.Nonempty := by decide

theorem sigma_35615 : ∑ d ∈ D35615, (d - 1 : ℚ)⁻¹ = 143 / 140 := by
  unfold D35615; norm_num

theorem B_35615 : ∑ d ∈ D35615, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 703 / 140 := by
  unfold D35615; norm_num

theorem bound_35615 : ∀ p, p.1 ∈ D35615 → 1 ≤ p.2 → labelWeight p < 2335 → p.2 < 8 :=
  bound_of_pow D35615_ge (by decide)

theorem labelsBelow_35615_36 : labelsBelow D35615 1 36 = ls35615.toFinset := by
  rw [labelsBelow_trunc (Y := 36) bound_35615 (by decide) 36 (by decide) (by decide)]
  decide

theorem cap_35615 : ∑ q ∈ ls35615.toFinset, labelWeight q = 90 := by decide

theorem ls35615_nodup : ls35615.Nodup := by decide

def M35615_0 : List ℕ :=
  [43, 66, 16, 104, 4, 17, 74, 5, 48, 12,
   25, 18, 13, 6, 19, 44, 7, 50, 14, 27,
   51, 15, 39, 112, 46, 59, 82, 47, 70, 20,
   108, 71, 21, 78, 28, 52, 79, 29, 22, 110,
   60, 23, 111, 30, 54]

theorem M35615_0_ok : ∀ i ∈ Finset.range 45,
    maskSum ls35615 (lgetD M35615_0 i) = i + 23 := by decide

theorem tab_35615 : ∀ n, 23 ≤ n → n ≤ 67 → ∃ m, maskSum ls35615 m = n := by
  intro n h1 h2
  refine ⟨lgetD M35615_0 (n - 23), ?_⟩
  have h := M35615_0_ok (n - 23) (Finset.mem_range.mpr (by omega))
  omega

theorem seed_35615 : ∀ n, 23 ≤ n → n + 23 ≤ ∑ q ∈ labelsBelow D35615 1 36, labelWeight q →
    ∃ u ⊆ labelsBelow D35615 1 36, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable (E := 23) (lo := 23) (hi := 67)
    ls35615_nodup labelsBelow_35615_36 cap_35615 (by decide) tab_35615

theorem seed_35615_wit : ∀ n ∈ Finset.Icc 23 (∑ q ∈ ls35615.toFinset, labelWeight q - 23),
    ∃ u ∈ ls35615.toFinset.powerset, ∑ q ∈ u, labelWeight q = n := by
  refine wit_of_subset_cover (Lx := ls35615.toFinset) (E := 23) ?_
  intro n hn1 hn2
  rw [cap_35615] at hn2
  have hn2' : n + 23 ≤ ∑ q ∈ labelsBelow D35615 1 36, labelWeight q := by
    rw [labelsBelow_35615_36, cap_35615]; exact hn2
  obtain ⟨u, hu, hsum⟩ := seed_35615 n hn1 hn2'
  rw [labelsBelow_35615_36] at hu
  exact ⟨u, hu, hsum⟩

theorem weights_35615 : ∀ q ∈ truncRow D35615 8 2335, 36 ≤ labelWeight q →
    labelWeight q ∈ pts35615 := by decide

theorem margin_35615 : ∀ w ∈ pts35615, 36 ≤ w ∧ w ≤ 2335 ∧
    w + 2 * 23 ≤ (∑ q ∈ truncRow D35615 8 w, labelWeight q) + 1 := by decide

theorem W0_35615 :
    (∑ d ∈ D35615, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (23 : ℚ) - 1 ≤
      (2335 : ℚ) * ((∑ d ∈ D35615, (d - 1 : ℚ)⁻¹) - 1) := by
  rw [B_35615, sigma_35615]; norm_num

/-- **Erdős 124 for `k = 1` and every tuple containing `{3, 5, 6, 15}`.** -/
theorem erdos124_of_contains_35615 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({3, 5, 6, 15} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  erdos124_of_seed_data (D₀ := D35615) (J := 8) (Y := 36) (W₀ := 2335) (E := 23) (C := 90)
    (L := pts35615) (Lx := ls35615.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) D35615_ge hsub D35615_nonempty
    bound_35615 (by decide) (by decide) (by decide)
    (by rw [sigma_35615]; norm_num) W0_35615
    labelsBelow_35615_36 seed_35615_wit cap_35615 (by decide) (by decide)
    weights_35615 margin_35615 (by decide) (by decide)

/-! ## Class 2: `D₀ = {3, 5, 6, 18}`, `Y = 36`, `E = 23`, `W₀ = 5668`, `J = 8` -/

def D35618 : Finset ℕ := {3, 5, 6, 18}

def ls35618 : List (ℕ × ℕ) := [(3, 1), (3, 2), (3, 3), (5, 1), (5, 2), (6, 1), (18, 1)]

def pts35618 : List ℕ := [36, 81, 125, 216, 243, 324, 625, 729, 1296, 2187, 3125, 5667]

theorem D35618_ge : ∀ d ∈ D35618, 2 ≤ d := by decide

theorem D35618_nonempty : D35618.Nonempty := by decide

theorem sigma_35618 : ∑ d ∈ D35618, (d - 1 : ℚ)⁻¹ = 343 / 340 := by
  unfold D35618; norm_num

theorem B_35618 : ∑ d ∈ D35618, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 1703 / 340 := by
  unfold D35618; norm_num

theorem bound_35618 : ∀ p, p.1 ∈ D35618 → 1 ≤ p.2 → labelWeight p < 5668 → p.2 < 8 :=
  bound_of_pow D35618_ge (by decide)

theorem labelsBelow_35618_36 : labelsBelow D35618 1 36 = ls35618.toFinset := by
  rw [labelsBelow_trunc (Y := 36) bound_35618 (by decide) 36 (by decide) (by decide)]
  decide

theorem cap_35618 : ∑ q ∈ ls35618.toFinset, labelWeight q = 93 := by decide

theorem ls35618_nodup : ls35618.Nodup := by decide

def M35618_0 : List ℕ :=
  [43, 96, 16, 73, 4, 17, 104, 5, 48, 12,
   25, 18, 13, 6, 19, 44, 7, 50, 14, 27,
   51, 15, 39, 81, 46, 59, 112, 47, 89, 20,
   77, 70, 21, 108, 28, 52, 78, 29, 22, 79,
   60, 23, 110, 30, 54, 111, 31, 55]

theorem M35618_0_ok : ∀ i ∈ Finset.range 48,
    maskSum ls35618 (lgetD M35618_0 i) = i + 23 := by decide

theorem tab_35618 : ∀ n, 23 ≤ n → n ≤ 70 → ∃ m, maskSum ls35618 m = n := by
  intro n h1 h2
  refine ⟨lgetD M35618_0 (n - 23), ?_⟩
  have h := M35618_0_ok (n - 23) (Finset.mem_range.mpr (by omega))
  omega

theorem seed_35618 : ∀ n, 23 ≤ n → n + 23 ≤ ∑ q ∈ labelsBelow D35618 1 36, labelWeight q →
    ∃ u ⊆ labelsBelow D35618 1 36, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable (E := 23) (lo := 23) (hi := 70)
    ls35618_nodup labelsBelow_35618_36 cap_35618 (by decide) tab_35618

theorem seed_35618_wit : ∀ n ∈ Finset.Icc 23 (∑ q ∈ ls35618.toFinset, labelWeight q - 23),
    ∃ u ∈ ls35618.toFinset.powerset, ∑ q ∈ u, labelWeight q = n := by
  refine wit_of_subset_cover (Lx := ls35618.toFinset) (E := 23) ?_
  intro n hn1 hn2
  rw [cap_35618] at hn2
  have hn2' : n + 23 ≤ ∑ q ∈ labelsBelow D35618 1 36, labelWeight q := by
    rw [labelsBelow_35618_36, cap_35618]; exact hn2
  obtain ⟨u, hu, hsum⟩ := seed_35618 n hn1 hn2'
  rw [labelsBelow_35618_36] at hu
  exact ⟨u, hu, hsum⟩

theorem weights_35618 : ∀ q ∈ truncRow D35618 8 5668, 36 ≤ labelWeight q →
    labelWeight q ∈ pts35618 := by decide

theorem margin_35618 : ∀ w ∈ pts35618, 36 ≤ w ∧ w ≤ 5668 ∧
    w + 2 * 23 ≤ (∑ q ∈ truncRow D35618 8 w, labelWeight q) + 1 := by decide

theorem W0_35618 :
    (∑ d ∈ D35618, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (23 : ℚ) - 1 ≤
      (5668 : ℚ) * ((∑ d ∈ D35618, (d - 1 : ℚ)⁻¹) - 1) := by
  rw [B_35618, sigma_35618]; norm_num

/-- **Erdős 124 for `k = 1` and every tuple containing `{3, 5, 6, 18}`.** -/
theorem erdos124_of_contains_35618 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({3, 5, 6, 18} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  erdos124_of_seed_data (D₀ := D35618) (J := 8) (Y := 36) (W₀ := 5668) (E := 23) (C := 93)
    (L := pts35618) (Lx := ls35618.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) D35618_ge hsub D35618_nonempty
    bound_35618 (by decide) (by decide) (by decide)
    (by rw [sigma_35618]; norm_num) W0_35618
    labelsBelow_35618_36 seed_35618_wit cap_35618 (by decide) (by decide)
    weights_35618 margin_35618 (by decide) (by decide)

/-! ## Class 3: `D₀ = {3, 4, 7, 10}`, `Y = 64`, `E = 19`, `W₀ = 379`, `J = 6` -/

def D34710 : Finset ℕ := {3, 4, 7, 10}

def ls34710 : List (ℕ × ℕ) :=
  [(3, 1), (3, 2), (3, 3), (4, 1), (4, 2), (7, 1), (7, 2), (10, 1)]

def pts34710 : List ℕ := [64, 81, 100, 243, 256, 343, 378]

theorem D34710_ge : ∀ d ∈ D34710, 2 ≤ d := by decide

theorem D34710_nonempty : D34710.Nonempty := by decide

theorem sigma_34710 : ∑ d ∈ D34710, (d - 1 : ℚ)⁻¹ = 10 / 9 := by
  unfold D34710; norm_num

theorem B_34710 : ∑ d ∈ D34710, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 46 / 9 := by
  unfold D34710; norm_num

theorem bound_34710 : ∀ p, p.1 ∈ D34710 → 1 ≤ p.2 → labelWeight p < 379 → p.2 < 6 :=
  bound_of_pow D34710_ge (by decide)

theorem labelsBelow_34710_64 : labelsBelow D34710 1 64 = ls34710.toFinset := by
  rw [labelsBelow_trunc (Y := 64) bound_34710 (by decide) 64 (by decide) (by decide)]
  decide

theorem cap_34710 : ∑ q ∈ ls34710.toFinset, labelWeight q = 125 := by decide

theorem ls34710_nodup : ls34710.Nodup := by decide

def M34710_0 : List ℕ :=
  [17, 24, 168, 131, 25, 169, 18, 49, 4, 19,
   26, 5, 12, 27, 153, 13, 51, 6, 37, 44,
   7, 14, 45, 155, 15, 141, 179, 21, 28, 172,
   64, 29, 173, 22, 53, 60, 23, 30, 61, 66,
   31, 104, 67, 55, 62, 188, 75, 63, 189, 81,
   88, 232, 195, 89, 190, 82, 113, 68, 83, 90,
   69, 76, 91, 217]

def M34710_1 : List ℕ :=
  [77, 115, 70, 101, 108, 71, 78, 109, 219, 79,
   205, 243, 85, 92, 236, 199, 93, 237, 86, 117,
   124, 87, 94, 125]

theorem M34710_0_ok : ∀ i ∈ Finset.range 64,
    maskSum ls34710 (lgetD M34710_0 i) = i + 19 := by decide

theorem M34710_1_ok : ∀ i ∈ Finset.range 24,
    maskSum ls34710 (lgetD M34710_1 i) = i + 83 := by decide

theorem tab_34710 : ∀ n, 19 ≤ n → n ≤ 106 → ∃ m, maskSum ls34710 m = n := by
  intro n h1 h2
  by_cases c0 : n < 83
  · refine ⟨lgetD M34710_0 (n - 19), ?_⟩
    have h := M34710_0_ok (n - 19) (Finset.mem_range.mpr (by omega))
    omega
  · refine ⟨lgetD M34710_1 (n - 83), ?_⟩
    have h := M34710_1_ok (n - 83) (Finset.mem_range.mpr (by omega))
    omega

theorem seed_34710 : ∀ n, 19 ≤ n → n + 19 ≤ ∑ q ∈ labelsBelow D34710 1 64, labelWeight q →
    ∃ u ⊆ labelsBelow D34710 1 64, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable (E := 19) (lo := 19) (hi := 106)
    ls34710_nodup labelsBelow_34710_64 cap_34710 (by decide) tab_34710

theorem seed_34710_wit : ∀ n ∈ Finset.Icc 19 (∑ q ∈ ls34710.toFinset, labelWeight q - 19),
    ∃ u ∈ ls34710.toFinset.powerset, ∑ q ∈ u, labelWeight q = n := by
  refine wit_of_subset_cover (Lx := ls34710.toFinset) (E := 19) ?_
  intro n hn1 hn2
  rw [cap_34710] at hn2
  have hn2' : n + 19 ≤ ∑ q ∈ labelsBelow D34710 1 64, labelWeight q := by
    rw [labelsBelow_34710_64, cap_34710]; exact hn2
  obtain ⟨u, hu, hsum⟩ := seed_34710 n hn1 hn2'
  rw [labelsBelow_34710_64] at hu
  exact ⟨u, hu, hsum⟩

theorem weights_34710 : ∀ q ∈ truncRow D34710 6 379, 64 ≤ labelWeight q →
    labelWeight q ∈ pts34710 := by decide

theorem margin_34710 : ∀ w ∈ pts34710, 64 ≤ w ∧ w ≤ 379 ∧
    w + 2 * 19 ≤ (∑ q ∈ truncRow D34710 6 w, labelWeight q) + 1 := by decide

theorem W0_34710 :
    (∑ d ∈ D34710, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (19 : ℚ) - 1 ≤
      (379 : ℚ) * ((∑ d ∈ D34710, (d - 1 : ℚ)⁻¹) - 1) := by
  rw [B_34710, sigma_34710]; norm_num

/-- **Erdős 124 for `k = 1` and every tuple containing `{3, 4, 7, 10}`.** -/
theorem erdos124_of_contains_34710 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({3, 4, 7, 10} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  erdos124_of_seed_data (D₀ := D34710) (J := 6) (Y := 64) (W₀ := 379) (E := 19) (C := 125)
    (L := pts34710) (Lx := ls34710.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) D34710_ge hsub D34710_nonempty
    bound_34710 (by decide) (by decide) (by decide)
    (by rw [sigma_34710]; norm_num) W0_34710
    labelsBelow_34710_64 seed_34710_wit cap_34710 (by decide) (by decide)
    weights_34710 margin_34710 (by decide) (by decide)

/-! ## Class 4: `D₀ = {3, 4, 7, 14}`, `Y = 64`, `E = 23`, `W₀ = 651`, `J = 6` -/

def D34714 : Finset ℕ := {3, 4, 7, 14}

def ls34714 : List (ℕ × ℕ) :=
  [(3, 1), (3, 2), (3, 3), (4, 1), (4, 2), (7, 1), (7, 2), (14, 1)]

def pts34714 : List ℕ := [64, 81, 196, 243, 256, 343, 650]

theorem D34714_ge : ∀ d ∈ D34714, 2 ≤ d := by decide

theorem D34714_nonempty : D34714.Nonempty := by decide

theorem sigma_34714 : ∑ d ∈ D34714, (d - 1 : ℚ)⁻¹ = 14 / 13 := by
  unfold D34714; norm_num

theorem B_34714 : ∑ d ∈ D34714, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 66 / 13 := by
  unfold D34714; norm_num

theorem bound_34714 : ∀ p, p.1 ∈ D34714 → 1 ≤ p.2 → labelWeight p < 651 → p.2 < 6 :=
  bound_of_pow D34714_ge (by decide)

theorem labelsBelow_34714_64 : labelsBelow D34714 1 64 = ls34714.toFinset := by
  rw [labelsBelow_trunc (Y := 64) bound_34714 (by decide) 64 (by decide) (by decide)]
  decide

theorem cap_34714 : ∑ q ∈ ls34714.toFinset, labelWeight q = 129 := by decide

theorem ls34714_nodup : ls34714.Nodup := by decide

def M34714_0 : List ℕ :=
  [25, 161, 18, 49, 4, 19, 26, 5, 12, 27,
   145, 13, 51, 6, 37, 44, 7, 14, 45, 147,
   15, 133, 140, 21, 28, 141, 64, 29, 165, 22,
   53, 60, 23, 30, 61, 66, 31, 104, 67, 55,
   62, 157, 75, 63, 181, 81, 88, 158, 189, 89,
   159, 82, 113, 68, 83, 90, 69, 76, 91, 209,
   77, 115, 70, 101]

def M34714_1 : List ℕ :=
  [108, 71, 78, 109, 211, 79, 197, 204, 85, 92,
   205, 243, 93, 229, 86, 117, 124, 87, 94, 125]

theorem M34714_0_ok : ∀ i ∈ Finset.range 64,
    maskSum ls34714 (lgetD M34714_0 i) = i + 23 := by decide

theorem M34714_1_ok : ∀ i ∈ Finset.range 20,
    maskSum ls34714 (lgetD M34714_1 i) = i + 87 := by decide

theorem tab_34714 : ∀ n, 23 ≤ n → n ≤ 106 → ∃ m, maskSum ls34714 m = n := by
  intro n h1 h2
  by_cases c0 : n < 87
  · refine ⟨lgetD M34714_0 (n - 23), ?_⟩
    have h := M34714_0_ok (n - 23) (Finset.mem_range.mpr (by omega))
    omega
  · refine ⟨lgetD M34714_1 (n - 87), ?_⟩
    have h := M34714_1_ok (n - 87) (Finset.mem_range.mpr (by omega))
    omega

theorem seed_34714 : ∀ n, 23 ≤ n → n + 23 ≤ ∑ q ∈ labelsBelow D34714 1 64, labelWeight q →
    ∃ u ⊆ labelsBelow D34714 1 64, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable (E := 23) (lo := 23) (hi := 106)
    ls34714_nodup labelsBelow_34714_64 cap_34714 (by decide) tab_34714

theorem seed_34714_wit : ∀ n ∈ Finset.Icc 23 (∑ q ∈ ls34714.toFinset, labelWeight q - 23),
    ∃ u ∈ ls34714.toFinset.powerset, ∑ q ∈ u, labelWeight q = n := by
  refine wit_of_subset_cover (Lx := ls34714.toFinset) (E := 23) ?_
  intro n hn1 hn2
  rw [cap_34714] at hn2
  have hn2' : n + 23 ≤ ∑ q ∈ labelsBelow D34714 1 64, labelWeight q := by
    rw [labelsBelow_34714_64, cap_34714]; exact hn2
  obtain ⟨u, hu, hsum⟩ := seed_34714 n hn1 hn2'
  rw [labelsBelow_34714_64] at hu
  exact ⟨u, hu, hsum⟩

theorem weights_34714 : ∀ q ∈ truncRow D34714 6 651, 64 ≤ labelWeight q →
    labelWeight q ∈ pts34714 := by decide

theorem margin_34714 : ∀ w ∈ pts34714, 64 ≤ w ∧ w ≤ 651 ∧
    w + 2 * 23 ≤ (∑ q ∈ truncRow D34714 6 w, labelWeight q) + 1 := by decide

theorem W0_34714 :
    (∑ d ∈ D34714, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (23 : ℚ) - 1 ≤
      (651 : ℚ) * ((∑ d ∈ D34714, (d - 1 : ℚ)⁻¹) - 1) := by
  rw [B_34714, sigma_34714]; norm_num

/-- **Erdős 124 for `k = 1` and every tuple containing `{3, 4, 7, 14}`.** -/
theorem erdos124_of_contains_34714 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({3, 4, 7, 14} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  erdos124_of_seed_data (D₀ := D34714) (J := 6) (Y := 64) (W₀ := 651) (E := 23) (C := 129)
    (L := pts34714) (Lx := ls34714.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) D34714_ge hsub D34714_nonempty
    bound_34714 (by decide) (by decide) (by decide)
    (by rw [sigma_34714]; norm_num) W0_34714
    labelsBelow_34714_64 seed_34714_wit cap_34714 (by decide) (by decide)
    weights_34714 margin_34714 (by decide) (by decide)

/-! ## Class 5: `D₀ = {3, 5, 7, 10}`, `Y = 81`, `E = 24`, `W₀ = 1873`, `J = 7` -/

def D35710 : Finset ℕ := {3, 5, 7, 10}

def ls35710 : List (ℕ × ℕ) :=
  [(3, 1), (3, 2), (3, 3), (5, 1), (5, 2), (7, 1), (7, 2), (10, 1)]

def pts35710 : List ℕ := [81, 100, 125, 243, 343, 625, 729, 1000, 1872]

theorem D35710_ge : ∀ d ∈ D35710, 2 ≤ d := by decide

theorem D35710_nonempty : D35710.Nonempty := by decide

theorem sigma_35710 : ∑ d ∈ D35710, (d - 1 : ℚ)⁻¹ = 37 / 36 := by
  unfold D35710; norm_num

theorem B_35710 : ∑ d ∈ D35710, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 181 / 36 := by
  unfold D35710; norm_num

theorem bound_35710 : ∀ p, p.1 ∈ D35710 → 1 ≤ p.2 → labelWeight p < 1873 → p.2 < 7 :=
  bound_of_pow D35710_ge (by decide)

theorem labelsBelow_35710_81 : labelsBelow D35710 1 81 = ls35710.toFinset := by
  rw [labelsBelow_trunc (Y := 81) bound_35710 (by decide) 81 (by decide) (by decide)]
  decide

theorem cap_35710 : ∑ q ∈ ls35710.toFinset, labelWeight q = 135 := by decide

theorem ls35710_nodup : ls35710.Nodup := by decide

def M35710_0 : List ℕ :=
  [43, 16, 162, 4, 17, 163, 5, 170, 12, 25,
   18, 13, 6, 19, 145, 7, 57, 14, 27, 38,
   15, 141, 39, 147, 46, 59, 185, 47, 20, 166,
   72, 21, 96, 28, 66, 52, 29, 22, 53, 74,
   23, 98, 30, 61, 54, 31, 106, 55, 181, 62,
   80, 226, 63, 81, 182, 69, 234, 76, 89, 82,
   77, 70, 83, 209]

def M35710_1 : List ℕ :=
  [71, 121, 78, 91, 102, 79, 205, 103, 211, 110,
   123, 249, 111, 84, 230, 207, 85, 231, 92, 238,
   116, 93, 86, 117]

theorem M35710_0_ok : ∀ i ∈ Finset.range 64,
    maskSum ls35710 (lgetD M35710_0 i) = i + 24 := by decide

theorem M35710_1_ok : ∀ i ∈ Finset.range 24,
    maskSum ls35710 (lgetD M35710_1 i) = i + 88 := by decide

theorem tab_35710 : ∀ n, 24 ≤ n → n ≤ 111 → ∃ m, maskSum ls35710 m = n := by
  intro n h1 h2
  by_cases c0 : n < 88
  · refine ⟨lgetD M35710_0 (n - 24), ?_⟩
    have h := M35710_0_ok (n - 24) (Finset.mem_range.mpr (by omega))
    omega
  · refine ⟨lgetD M35710_1 (n - 88), ?_⟩
    have h := M35710_1_ok (n - 88) (Finset.mem_range.mpr (by omega))
    omega

theorem seed_35710 : ∀ n, 24 ≤ n → n + 24 ≤ ∑ q ∈ labelsBelow D35710 1 81, labelWeight q →
    ∃ u ⊆ labelsBelow D35710 1 81, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable (E := 24) (lo := 24) (hi := 111)
    ls35710_nodup labelsBelow_35710_81 cap_35710 (by decide) tab_35710

theorem seed_35710_wit : ∀ n ∈ Finset.Icc 24 (∑ q ∈ ls35710.toFinset, labelWeight q - 24),
    ∃ u ∈ ls35710.toFinset.powerset, ∑ q ∈ u, labelWeight q = n := by
  refine wit_of_subset_cover (Lx := ls35710.toFinset) (E := 24) ?_
  intro n hn1 hn2
  rw [cap_35710] at hn2
  have hn2' : n + 24 ≤ ∑ q ∈ labelsBelow D35710 1 81, labelWeight q := by
    rw [labelsBelow_35710_81, cap_35710]; exact hn2
  obtain ⟨u, hu, hsum⟩ := seed_35710 n hn1 hn2'
  rw [labelsBelow_35710_81] at hu
  exact ⟨u, hu, hsum⟩

theorem weights_35710 : ∀ q ∈ truncRow D35710 7 1873, 81 ≤ labelWeight q →
    labelWeight q ∈ pts35710 := by decide

theorem margin_35710 : ∀ w ∈ pts35710, 81 ≤ w ∧ w ≤ 1873 ∧
    w + 2 * 24 ≤ (∑ q ∈ truncRow D35710 7 w, labelWeight q) + 1 := by decide

theorem W0_35710 :
    (∑ d ∈ D35710, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (24 : ℚ) - 1 ≤
      (1873 : ℚ) * ((∑ d ∈ D35710, (d - 1 : ℚ)⁻¹) - 1) := by
  rw [B_35710, sigma_35710]; norm_num

/-- **Erdős 124 for `k = 1` and every tuple containing `{3, 5, 7, 10}`.** -/
theorem erdos124_of_contains_35710 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({3, 5, 7, 10} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  erdos124_of_seed_data (D₀ := D35710) (J := 7) (Y := 81) (W₀ := 1873) (E := 24) (C := 135)
    (L := pts35710) (Lx := ls35710.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) D35710_ge hsub D35710_nonempty
    bound_35710 (by decide) (by decide) (by decide)
    (by rw [sigma_35710]; norm_num) W0_35710
    labelsBelow_35710_81 seed_35710_wit cap_35710 (by decide) (by decide)
    weights_35710 margin_35710 (by decide) (by decide)

/-! ## Class 6: `D₀ = {3, 6, 7, 8}`, `Y = 64`, `E = 33`, `W₀ = 7351`, `J = 9` -/

def D3678 : Finset ℕ := {3, 6, 7, 8}

def ls3678 : List (ℕ × ℕ) :=
  [(3, 1), (3, 2), (3, 3), (6, 1), (6, 2), (7, 1), (7, 2), (8, 1)]

def pts3678 : List ℕ :=
  [64, 81, 216, 243, 343, 512, 729, 1296, 2187, 2401, 4096, 6561, 7350]

theorem D3678_ge : ∀ d ∈ D3678, 2 ≤ d := by decide

theorem D3678_nonempty : D3678.Nonempty := by decide

theorem sigma_3678 : ∑ d ∈ D3678, (d - 1 : ℚ)⁻¹ = 106 / 105 := by
  unfold D3678; norm_num

theorem B_3678 : ∑ d ∈ D3678, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 526 / 105 := by
  unfold D3678; norm_num

theorem bound_3678 : ∀ p, p.1 ∈ D3678 → 1 ≤ p.2 → labelWeight p < 7351 → p.2 < 9 :=
  bound_of_pow D3678_ge (by decide)

theorem labelsBelow_3678_64 : labelsBelow D3678 1 64 = ls3678.toFinset := by
  rw [labelsBelow_trunc (Y := 64) bound_3678 (by decide) 64 (by decide) (by decide)]
  decide

theorem cap_3678 : ∑ q ∈ ls3678.toFinset, labelWeight q = 145 := by decide

theorem ls3678_nodup : ls3678.Nodup := by decide

def M3678_0 : List ℕ :=
  [12, 36, 132, 6, 37, 133, 7, 44, 140, 14,
   38, 134, 15, 39, 135, 19, 46, 142, 26, 47,
   143, 27, 51, 96, 174, 58, 97, 175, 59, 104,
   20, 74, 98, 21, 75, 99, 28, 52, 106, 22,
   53, 107, 23, 60, 156, 30, 54, 150, 31, 55,
   100, 188, 62, 101, 182, 63, 108, 183, 78, 102,
   190, 79, 103, 191]

def M3678_1 : List ℕ :=
  [83, 110, 206, 90, 111, 207, 91, 115, 211, 238,
   122, 218, 239, 123, 219, 84]

theorem M3678_0_ok : ∀ i ∈ Finset.range 64,
    maskSum ls3678 (lgetD M3678_0 i) = i + 33 := by decide

theorem M3678_1_ok : ∀ i ∈ Finset.range 16,
    maskSum ls3678 (lgetD M3678_1 i) = i + 97 := by decide

theorem tab_3678 : ∀ n, 33 ≤ n → n ≤ 112 → ∃ m, maskSum ls3678 m = n := by
  intro n h1 h2
  by_cases c0 : n < 97
  · refine ⟨lgetD M3678_0 (n - 33), ?_⟩
    have h := M3678_0_ok (n - 33) (Finset.mem_range.mpr (by omega))
    omega
  · refine ⟨lgetD M3678_1 (n - 97), ?_⟩
    have h := M3678_1_ok (n - 97) (Finset.mem_range.mpr (by omega))
    omega

theorem seed_3678 : ∀ n, 33 ≤ n → n + 33 ≤ ∑ q ∈ labelsBelow D3678 1 64, labelWeight q →
    ∃ u ⊆ labelsBelow D3678 1 64, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable (E := 33) (lo := 33) (hi := 112)
    ls3678_nodup labelsBelow_3678_64 cap_3678 (by decide) tab_3678

theorem seed_3678_wit : ∀ n ∈ Finset.Icc 33 (∑ q ∈ ls3678.toFinset, labelWeight q - 33),
    ∃ u ∈ ls3678.toFinset.powerset, ∑ q ∈ u, labelWeight q = n := by
  refine wit_of_subset_cover (Lx := ls3678.toFinset) (E := 33) ?_
  intro n hn1 hn2
  rw [cap_3678] at hn2
  have hn2' : n + 33 ≤ ∑ q ∈ labelsBelow D3678 1 64, labelWeight q := by
    rw [labelsBelow_3678_64, cap_3678]; exact hn2
  obtain ⟨u, hu, hsum⟩ := seed_3678 n hn1 hn2'
  rw [labelsBelow_3678_64] at hu
  exact ⟨u, hu, hsum⟩

theorem weights_3678 : ∀ q ∈ truncRow D3678 9 7351, 64 ≤ labelWeight q →
    labelWeight q ∈ pts3678 := by decide

theorem margin_3678 : ∀ w ∈ pts3678, 64 ≤ w ∧ w ≤ 7351 ∧
    w + 2 * 33 ≤ (∑ q ∈ truncRow D3678 9 w, labelWeight q) + 1 := by decide

theorem W0_3678 :
    (∑ d ∈ D3678, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (33 : ℚ) - 1 ≤
      (7351 : ℚ) * ((∑ d ∈ D3678, (d - 1 : ℚ)⁻¹) - 1) := by
  rw [B_3678, sigma_3678]; norm_num

/-- **Erdős 124 for `k = 1` and every tuple containing `{3, 6, 7, 8}`.** -/
theorem erdos124_of_contains_3678 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({3, 6, 7, 8} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  erdos124_of_seed_data (D₀ := D3678) (J := 9) (Y := 64) (W₀ := 7351) (E := 33) (C := 145)
    (L := pts3678) (Lx := ls3678.toFinset)
    (fun d hd ↦ by have := hD d hd; omega) D3678_ge hsub D3678_nonempty
    bound_3678 (by decide) (by decide) (by decide)
    (by rw [sigma_3678]; norm_num) W0_3678
    labelsBelow_3678_64 seed_3678_wit cap_3678 (by decide) (by decide)
    weights_3678 margin_3678 (by decide) (by decide)

end Erdos124.Paper.ClassF
