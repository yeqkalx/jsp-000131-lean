import Erdos124.Paper.Sec27_ClassD

/-!
# Section 27, class I: Erdős 124 for five more classes of tuples

This file proves the `k = 1` case of Erdős 124 for **five** infinite classes of tuples, all
obtained by instantiating the generic driver `Erdos124.Paper.ClassD.erdos124_of_seed_data`.

| `D₀` | `k` | `Y` | `E` | `C₀` | `W₀` | `J` |
| --- | --- | --- | --- | --- | --- | --- |
| `{4, 5, 6, 8, 9}` | `1` | `25` | `8` | `48` | `412` | `5` |
| `{4, 6, 7, 8, 9, 10}` | `1` | `16` | `6` | `44` | `229` | `4` |
| `{4, 6, 8, 9, 10, 11}` | `1` | `16` | `8` | `48` | `1790` | `6` |
| `{4, 6, 7, 8, 9, 11}` | `1` | `16` | `6` | `45` | `267` | `5` |
| `{3, 7, 8, 10, 11}` | `1` | `27` | `7` | `48` | `922` | `7` |

In every case the labels of `D₀` below the small cap `Y` are exactly six, so the seed cover
(`[E, C₀ − E]` inside the subset sums of those labels) is a single `decide` over `L.powerset`.
The finite margin obligation on `[Y, W₀)` is discharged by one `decide` over the explicit list of
check points, after truncating the exponent range to `J` (`truncRow`).

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.ClassI

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.ClassD

/-! ## Class 1: `D₀ = {4, 5, 6, 8, 9}`, `Y = 25`, `E = 8`, `W₀ = 412` -/

def D45689 : Finset ℕ := {4, 5, 6, 8, 9}

def L45689 : Finset (ℕ × ℕ) := [(4, 1), (4, 2), (5, 1), (6, 1), (8, 1), (9, 1)].toFinset

def pts45689 : List ℕ := [25, 36, 64, 81, 125, 216, 256, 411]

theorem D45689_ge : ∀ d ∈ D45689, 2 ≤ d := by decide

theorem D45689_nonempty : D45689.Nonempty := by decide

theorem sigma_45689 : ∑ d ∈ D45689, (d - 1 : ℚ)⁻¹ = 883 / 840 := by
  unfold D45689; norm_num

theorem B_45689 : ∑ d ∈ D45689, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 5083 / 840 := by
  unfold D45689; norm_num

theorem bound_45689 : ∀ p, p.1 ∈ D45689 → 1 ≤ p.2 → labelWeight p < 412 → p.2 < 5 :=
  bound_of_pow D45689_ge (by decide)

theorem labelsBelow_45689_25 : labelsBelow D45689 1 25 = L45689 := by
  rw [labelsBelow_trunc (Y := 25) bound_45689 (by decide) 25 (by decide) (by decide)]
  decide

theorem cap_45689 : ∑ q ∈ L45689, labelWeight q = 48 := by decide

theorem seed_45689_wit : ∀ n ∈ Finset.Icc 8 (∑ q ∈ L45689, labelWeight q - 8),
    ∃ u ∈ L45689.powerset, ∑ q ∈ u, labelWeight q = n := by decide

theorem weights_45689 : ∀ q ∈ truncRow D45689 5 412, 25 ≤ labelWeight q →
    labelWeight q ∈ pts45689 := by decide

theorem margin_45689 : ∀ w ∈ pts45689, 25 ≤ w ∧ w ≤ 412 ∧
    w + 2 * 8 ≤ (∑ q ∈ truncRow D45689 5 w, labelWeight q) + 1 := by decide

theorem W0_45689 :
    (∑ d ∈ D45689, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (8 : ℚ) - 1 ≤
      (412 : ℚ) * ((∑ d ∈ D45689, (d - 1 : ℚ)⁻¹) - 1) := by
  rw [B_45689, sigma_45689]; norm_num

/-- **Erdős 124 for `k = 1` and every tuple containing `{4, 5, 6, 8, 9}`.** -/
theorem erdos124_of_contains_45689 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({4, 5, 6, 8, 9} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  erdos124_of_seed_data (D₀ := D45689) (J := 5) (Y := 25) (W₀ := 412) (E := 8) (C := 48)
    (L := pts45689) (Lx := L45689)
    (fun d hd ↦ by have := hD d hd; omega) D45689_ge hsub D45689_nonempty
    bound_45689 (by decide) (by decide) (by decide)
    (by rw [sigma_45689]; norm_num) W0_45689
    labelsBelow_45689_25 seed_45689_wit cap_45689 (by decide) (by decide)
    weights_45689 margin_45689 (by decide) (by decide)

/-! ## Class 2: `D₀ = {4, 6, 7, 8, 9, 10}`, `Y = 16`, `E = 6`, `W₀ = 229` -/

def D4678910 : Finset ℕ := {4, 6, 7, 8, 9, 10}

def L4678910 : Finset (ℕ × ℕ) :=
  [(4, 1), (6, 1), (7, 1), (8, 1), (9, 1), (10, 1)].toFinset

def pts4678910 : List ℕ := [16, 36, 49, 64, 81, 100, 216, 228]

theorem D4678910_ge : ∀ d ∈ D4678910, 2 ≤ d := by decide

theorem D4678910_nonempty : D4678910.Nonempty := by decide

theorem sigma_4678910 : ∑ d ∈ D4678910, (d - 1 : ℚ)⁻¹ = 2719 / 2520 := by
  unfold D4678910; norm_num

theorem B_4678910 : ∑ d ∈ D4678910, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 17839 / 2520 := by
  unfold D4678910; norm_num

theorem bound_4678910 : ∀ p, p.1 ∈ D4678910 → 1 ≤ p.2 → labelWeight p < 229 → p.2 < 4 :=
  bound_of_pow D4678910_ge (by decide)

theorem labelsBelow_4678910_16 : labelsBelow D4678910 1 16 = L4678910 := by
  rw [labelsBelow_trunc (Y := 16) bound_4678910 (by decide) 16 (by decide) (by decide)]
  decide

theorem cap_4678910 : ∑ q ∈ L4678910, labelWeight q = 44 := by decide

theorem seed_4678910_wit : ∀ n ∈ Finset.Icc 6 (∑ q ∈ L4678910, labelWeight q - 6),
    ∃ u ∈ L4678910.powerset, ∑ q ∈ u, labelWeight q = n := by decide

theorem weights_4678910 : ∀ q ∈ truncRow D4678910 4 229, 16 ≤ labelWeight q →
    labelWeight q ∈ pts4678910 := by decide

theorem margin_4678910 : ∀ w ∈ pts4678910, 16 ≤ w ∧ w ≤ 229 ∧
    w + 2 * 6 ≤ (∑ q ∈ truncRow D4678910 4 w, labelWeight q) + 1 := by decide

theorem W0_4678910 :
    (∑ d ∈ D4678910, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (6 : ℚ) - 1 ≤
      (229 : ℚ) * ((∑ d ∈ D4678910, (d - 1 : ℚ)⁻¹) - 1) := by
  rw [B_4678910, sigma_4678910]; norm_num

/-- **Erdős 124 for `k = 1` and every tuple containing `{4, 6, 7, 8, 9, 10}`.** -/
theorem erdos124_of_contains_4678910 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({4, 6, 7, 8, 9, 10} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  erdos124_of_seed_data (D₀ := D4678910) (J := 4) (Y := 16) (W₀ := 229) (E := 6) (C := 44)
    (L := pts4678910) (Lx := L4678910)
    (fun d hd ↦ by have := hD d hd; omega) D4678910_ge hsub D4678910_nonempty
    bound_4678910 (by decide) (by decide) (by decide)
    (by rw [sigma_4678910]; norm_num) W0_4678910
    labelsBelow_4678910_16 seed_4678910_wit cap_4678910 (by decide) (by decide)
    weights_4678910 margin_4678910 (by decide) (by decide)

/-! ## Class 3: `D₀ = {4, 6, 8, 9, 10, 11}`, `Y = 16`, `E = 8`, `W₀ = 1790` -/

def D46891011 : Finset ℕ := {4, 6, 8, 9, 10, 11}

def L46891011 : Finset (ℕ × ℕ) :=
  [(4, 1), (6, 1), (8, 1), (9, 1), (10, 1), (11, 1)].toFinset

def pts46891011 : List ℕ :=
  [16, 36, 64, 81, 100, 121, 216, 256, 512, 729, 1000, 1024, 1296, 1331, 1789]

theorem D46891011_ge : ∀ d ∈ D46891011, 2 ≤ d := by decide

theorem D46891011_nonempty : D46891011.Nonempty := by decide

theorem sigma_46891011 : ∑ d ∈ D46891011, (d - 1 : ℚ)⁻¹ = 2551 / 2520 := by
  unfold D46891011; norm_num

theorem B_46891011 : ∑ d ∈ D46891011, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 17671 / 2520 := by
  unfold D46891011; norm_num

theorem bound_46891011 : ∀ p, p.1 ∈ D46891011 → 1 ≤ p.2 → labelWeight p < 1790 → p.2 < 6 :=
  bound_of_pow D46891011_ge (by decide)

theorem labelsBelow_46891011_16 : labelsBelow D46891011 1 16 = L46891011 := by
  rw [labelsBelow_trunc (Y := 16) bound_46891011 (by decide) 16 (by decide) (by decide)]
  decide

theorem cap_46891011 : ∑ q ∈ L46891011, labelWeight q = 48 := by decide

theorem seed_46891011_wit : ∀ n ∈ Finset.Icc 8 (∑ q ∈ L46891011, labelWeight q - 8),
    ∃ u ∈ L46891011.powerset, ∑ q ∈ u, labelWeight q = n := by decide

theorem weights_46891011 : ∀ q ∈ truncRow D46891011 6 1790, 16 ≤ labelWeight q →
    labelWeight q ∈ pts46891011 := by decide

theorem margin_46891011 : ∀ w ∈ pts46891011, 16 ≤ w ∧ w ≤ 1790 ∧
    w + 2 * 8 ≤ (∑ q ∈ truncRow D46891011 6 w, labelWeight q) + 1 := by decide

theorem W0_46891011 :
    (∑ d ∈ D46891011, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (8 : ℚ) - 1 ≤
      (1790 : ℚ) * ((∑ d ∈ D46891011, (d - 1 : ℚ)⁻¹) - 1) := by
  rw [B_46891011, sigma_46891011]; norm_num

/-- **Erdős 124 for `k = 1` and every tuple containing `{4, 6, 8, 9, 10, 11}`.** -/
theorem erdos124_of_contains_46891011 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({4, 6, 8, 9, 10, 11} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  erdos124_of_seed_data (D₀ := D46891011) (J := 6) (Y := 16) (W₀ := 1790) (E := 8) (C := 48)
    (L := pts46891011) (Lx := L46891011)
    (fun d hd ↦ by have := hD d hd; omega) D46891011_ge hsub D46891011_nonempty
    bound_46891011 (by decide) (by decide) (by decide)
    (by rw [sigma_46891011]; norm_num) W0_46891011
    labelsBelow_46891011_16 seed_46891011_wit cap_46891011 (by decide) (by decide)
    weights_46891011 margin_46891011 (by decide) (by decide)

/-! ## Class 4: `D₀ = {4, 6, 7, 8, 9, 11}`, `Y = 16`, `E = 6`, `W₀ = 267` -/

def D4678911 : Finset ℕ := {4, 6, 7, 8, 9, 11}

def L4678911 : Finset (ℕ × ℕ) :=
  [(4, 1), (6, 1), (7, 1), (8, 1), (9, 1), (11, 1)].toFinset

def pts4678911 : List ℕ := [16, 36, 49, 64, 81, 121, 216, 256, 266]

theorem D4678911_ge : ∀ d ∈ D4678911, 2 ≤ d := by decide

theorem D4678911_nonempty : D4678911.Nonempty := by decide

theorem sigma_4678911 : ∑ d ∈ D4678911, (d - 1 : ℚ)⁻¹ = 299 / 280 := by
  unfold D4678911; norm_num

theorem B_4678911 : ∑ d ∈ D4678911, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 1979 / 280 := by
  unfold D4678911; norm_num

theorem bound_4678911 : ∀ p, p.1 ∈ D4678911 → 1 ≤ p.2 → labelWeight p < 267 → p.2 < 5 :=
  bound_of_pow D4678911_ge (by decide)

theorem labelsBelow_4678911_16 : labelsBelow D4678911 1 16 = L4678911 := by
  rw [labelsBelow_trunc (Y := 16) bound_4678911 (by decide) 16 (by decide) (by decide)]
  decide

theorem cap_4678911 : ∑ q ∈ L4678911, labelWeight q = 45 := by decide

theorem seed_4678911_wit : ∀ n ∈ Finset.Icc 6 (∑ q ∈ L4678911, labelWeight q - 6),
    ∃ u ∈ L4678911.powerset, ∑ q ∈ u, labelWeight q = n := by decide

theorem weights_4678911 : ∀ q ∈ truncRow D4678911 5 267, 16 ≤ labelWeight q →
    labelWeight q ∈ pts4678911 := by decide

theorem margin_4678911 : ∀ w ∈ pts4678911, 16 ≤ w ∧ w ≤ 267 ∧
    w + 2 * 6 ≤ (∑ q ∈ truncRow D4678911 5 w, labelWeight q) + 1 := by decide

theorem W0_4678911 :
    (∑ d ∈ D4678911, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (6 : ℚ) - 1 ≤
      (267 : ℚ) * ((∑ d ∈ D4678911, (d - 1 : ℚ)⁻¹) - 1) := by
  rw [B_4678911, sigma_4678911]; norm_num

/-- **Erdős 124 for `k = 1` and every tuple containing `{4, 6, 7, 8, 9, 11}`.** -/
theorem erdos124_of_contains_4678911 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({4, 6, 7, 8, 9, 11} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  erdos124_of_seed_data (D₀ := D4678911) (J := 5) (Y := 16) (W₀ := 267) (E := 6) (C := 45)
    (L := pts4678911) (Lx := L4678911)
    (fun d hd ↦ by have := hD d hd; omega) D4678911_ge hsub D4678911_nonempty
    bound_4678911 (by decide) (by decide) (by decide)
    (by rw [sigma_4678911]; norm_num) W0_4678911
    labelsBelow_4678911_16 seed_4678911_wit cap_4678911 (by decide) (by decide)
    weights_4678911 margin_4678911 (by decide) (by decide)

/-! ## Class 5: `D₀ = {3, 7, 8, 10, 11}`, `Y = 27`, `E = 7`, `W₀ = 922` -/

def D3781011 : Finset ℕ := {3, 7, 8, 10, 11}

def L3781011 : Finset (ℕ × ℕ) :=
  [(3, 1), (3, 2), (7, 1), (8, 1), (10, 1), (11, 1)].toFinset

def pts3781011 : List ℕ := [27, 49, 64, 81, 100, 121, 243, 343, 512, 729, 921]

theorem D3781011_ge : ∀ d ∈ D3781011, 2 ≤ d := by decide

theorem D3781011_nonempty : D3781011.Nonempty := by decide

theorem sigma_3781011 : ∑ d ∈ D3781011, (d - 1 : ℚ)⁻¹ = 643 / 630 := by
  unfold D3781011; norm_num

theorem B_3781011 : ∑ d ∈ D3781011, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 3793 / 630 := by
  unfold D3781011; norm_num

theorem bound_3781011 : ∀ p, p.1 ∈ D3781011 → 1 ≤ p.2 → labelWeight p < 922 → p.2 < 7 :=
  bound_of_pow D3781011_ge (by decide)

theorem labelsBelow_3781011_27 : labelsBelow D3781011 1 27 = L3781011 := by
  rw [labelsBelow_trunc (Y := 27) bound_3781011 (by decide) 27 (by decide) (by decide)]
  decide

theorem cap_3781011 : ∑ q ∈ L3781011, labelWeight q = 48 := by decide

theorem seed_3781011_wit : ∀ n ∈ Finset.Icc 7 (∑ q ∈ L3781011, labelWeight q - 7),
    ∃ u ∈ L3781011.powerset, ∑ q ∈ u, labelWeight q = n := by decide

theorem weights_3781011 : ∀ q ∈ truncRow D3781011 7 922, 27 ≤ labelWeight q →
    labelWeight q ∈ pts3781011 := by decide

theorem margin_3781011 : ∀ w ∈ pts3781011, 27 ≤ w ∧ w ≤ 922 ∧
    w + 2 * 7 ≤ (∑ q ∈ truncRow D3781011 7 w, labelWeight q) + 1 := by decide

theorem W0_3781011 :
    (∑ d ∈ D3781011, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (7 : ℚ) - 1 ≤
      (922 : ℚ) * ((∑ d ∈ D3781011, (d - 1 : ℚ)⁻¹) - 1) := by
  rw [B_3781011, sigma_3781011]; norm_num

/-- **Erdős 124 for `k = 1` and every tuple containing `{3, 7, 8, 10, 11}`.** -/
theorem erdos124_of_contains_3781011 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({3, 7, 8, 10, 11} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  erdos124_of_seed_data (D₀ := D3781011) (J := 7) (Y := 27) (W₀ := 922) (E := 7) (C := 48)
    (L := pts3781011) (Lx := L3781011)
    (fun d hd ↦ by have := hD d hd; omega) D3781011_ge hsub D3781011_nonempty
    bound_3781011 (by decide) (by decide) (by decide)
    (by rw [sigma_3781011]; norm_num) W0_3781011
    labelsBelow_3781011_27 seed_3781011_wit cap_3781011 (by decide) (by decide)
    weights_3781011 margin_3781011 (by decide) (by decide)

end Erdos124.Paper.ClassI
