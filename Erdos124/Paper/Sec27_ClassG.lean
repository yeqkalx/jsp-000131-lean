import Erdos124.Paper.Sec27_ClassD

/-!
# Section 27, class G: Erdős 124 for six more classes of tuples

This file proves the `k = 1` case of Erdős 124 for **six** further infinite classes of tuples,
all obtained by instantiating the generic driver `Erdos124.Paper.ClassD.erdos124_of_seed_data`
(which in turn is `Erdos124.Paper.Criterion.eventually_of_seed_family_capacity`):

| `D₀` | `k` | `Y` | `E` | `W₀` | `J` |
| --- | --- | --- | --- | --- | --- |
| `{3, 6, 7, 11, 16}` | `1` | `16` | `9` | `691` | `6` |
| `{3, 5, 10, 11, 16}` | `1` | `16` | `8` | `757` | `7` |
| `{4, 5, 6, 7, 14}` | `1` | `16` | `9` | `856` | `5` |
| `{4, 5, 6, 8, 12}` | `1` | `16` | `8` | `1230` | `6` |
| `{3, 5, 10, 11, 12}` | `1` | `25` | `8` | `405` | `6` |
| `{3, 6, 8, 10, 12}` | `1` | `27` | `8` | `469` | `6` |

In every case the labels of `D₀` below the cap `Y` are at most six, so the seed cover is a
single `decide` over `L.powerset`, and the finite margin obligation on `[Y, W₀)` is discharged
by one `decide` over the explicit list of check points after truncating the exponent range
to `J` (`truncRow`).

No `sorry`, `admit`, custom `axiom` or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.ClassG

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.ClassD

/-! ## Class 1: `D₀ = {3, 6, 7, 11, 16}`, `Y = 16`, `E = 9`, `W₀ = 691` -/

def D3671116 : Finset ℕ := {3, 6, 7, 11, 16}

def L3671116 : Finset (ℕ × ℕ) := [(3, 1), (3, 2), (6, 1), (7, 1), (11, 1)].toFinset

def pts3671116 : List ℕ := [16, 27, 36, 49, 81, 121, 216, 243, 256, 343, 690]

theorem D3671116_ge : ∀ d ∈ D3671116, 2 ≤ d := by decide

theorem D3671116_nonempty : D3671116.Nonempty := by decide

theorem sigma_3671116 : ∑ d ∈ D3671116, (d - 1 : ℚ)⁻¹ = 31 / 30 := by
  unfold D3671116; norm_num

theorem B_3671116 : ∑ d ∈ D3671116, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 181 / 30 := by
  unfold D3671116; norm_num

theorem bound_3671116 : ∀ p, p.1 ∈ D3671116 → 1 ≤ p.2 → labelWeight p < 691 → p.2 < 6 :=
  bound_of_pow D3671116_ge (by decide)

theorem labelsBelow_3671116_16 : labelsBelow D3671116 1 16 = L3671116 := by
  rw [labelsBelow_trunc (Y := 16) bound_3671116 (by decide) 16 (by decide) (by decide)]
  decide

theorem cap_3671116 : ∑ q ∈ L3671116, labelWeight q = 36 := by decide

theorem seed_3671116_wit : ∀ n ∈ Finset.Icc 9 (∑ q ∈ L3671116, labelWeight q - 9),
    ∃ u ∈ L3671116.powerset, ∑ q ∈ u, labelWeight q = n := by decide

theorem weights_3671116 : ∀ q ∈ truncRow D3671116 6 691, 16 ≤ labelWeight q →
    labelWeight q ∈ pts3671116 := by decide

theorem margin_3671116 : ∀ w ∈ pts3671116, 16 ≤ w ∧ w ≤ 691 ∧
    w + 2 * 9 ≤ (∑ q ∈ truncRow D3671116 6 w, labelWeight q) + 1 := by decide

theorem W0_3671116 :
    (∑ d ∈ D3671116, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (9 : ℚ) - 1 ≤
      (691 : ℚ) * ((∑ d ∈ D3671116, (d - 1 : ℚ)⁻¹) - 1) := by
  rw [B_3671116, sigma_3671116]; norm_num

/-- **Erdős 124 for `k = 1` and every tuple containing `{3, 6, 7, 11, 16}`.** -/
theorem erdos124_of_contains_3671116 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({3, 6, 7, 11, 16} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  erdos124_of_seed_data (D₀ := D3671116) (J := 6) (Y := 16) (W₀ := 691) (E := 9) (C := 36)
    (L := pts3671116) (Lx := L3671116)
    (fun d hd ↦ by have := hD d hd; omega) D3671116_ge hsub D3671116_nonempty
    bound_3671116 (by decide) (by decide) (by decide)
    (by rw [sigma_3671116]; norm_num) W0_3671116
    labelsBelow_3671116_16 seed_3671116_wit cap_3671116 (by decide) (by decide)
    weights_3671116 margin_3671116 (by decide) (by decide)

/-! ## Class 2: `D₀ = {3, 5, 10, 11, 16}`, `Y = 16`, `E = 8`, `W₀ = 757` -/

def D35101116 : Finset ℕ := {3, 5, 10, 11, 16}

def L35101116 : Finset (ℕ × ℕ) := [(3, 1), (3, 2), (5, 1), (10, 1), (11, 1)].toFinset

def pts35101116 : List ℕ := [16, 25, 27, 81, 100, 121, 125, 243, 256, 625, 729, 756]

theorem D35101116_ge : ∀ d ∈ D35101116, 2 ≤ d := by decide

theorem D35101116_nonempty : D35101116.Nonempty := by decide

theorem sigma_35101116 : ∑ d ∈ D35101116, (d - 1 : ℚ)⁻¹ = 37 / 36 := by
  unfold D35101116; norm_num

theorem B_35101116 : ∑ d ∈ D35101116, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 217 / 36 := by
  unfold D35101116; norm_num

theorem bound_35101116 : ∀ p, p.1 ∈ D35101116 → 1 ≤ p.2 → labelWeight p < 757 → p.2 < 7 :=
  bound_of_pow D35101116_ge (by decide)

theorem labelsBelow_35101116_16 : labelsBelow D35101116 1 16 = L35101116 := by
  rw [labelsBelow_trunc (Y := 16) bound_35101116 (by decide) 16 (by decide) (by decide)]
  decide

theorem cap_35101116 : ∑ q ∈ L35101116, labelWeight q = 38 := by decide

theorem seed_35101116_wit : ∀ n ∈ Finset.Icc 8 (∑ q ∈ L35101116, labelWeight q - 8),
    ∃ u ∈ L35101116.powerset, ∑ q ∈ u, labelWeight q = n := by decide

theorem weights_35101116 : ∀ q ∈ truncRow D35101116 7 757, 16 ≤ labelWeight q →
    labelWeight q ∈ pts35101116 := by decide

theorem margin_35101116 : ∀ w ∈ pts35101116, 16 ≤ w ∧ w ≤ 757 ∧
    w + 2 * 8 ≤ (∑ q ∈ truncRow D35101116 7 w, labelWeight q) + 1 := by decide

theorem W0_35101116 :
    (∑ d ∈ D35101116, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (8 : ℚ) - 1 ≤
      (757 : ℚ) * ((∑ d ∈ D35101116, (d - 1 : ℚ)⁻¹) - 1) := by
  rw [B_35101116, sigma_35101116]; norm_num

/-- **Erdős 124 for `k = 1` and every tuple containing `{3, 5, 10, 11, 16}`.** -/
theorem erdos124_of_contains_35101116 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({3, 5, 10, 11, 16} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  erdos124_of_seed_data (D₀ := D35101116) (J := 7) (Y := 16) (W₀ := 757) (E := 8) (C := 38)
    (L := pts35101116) (Lx := L35101116)
    (fun d hd ↦ by have := hD d hd; omega) D35101116_ge hsub D35101116_nonempty
    bound_35101116 (by decide) (by decide) (by decide)
    (by rw [sigma_35101116]; norm_num) W0_35101116
    labelsBelow_35101116_16 seed_35101116_wit cap_35101116 (by decide) (by decide)
    weights_35101116 margin_35101116 (by decide) (by decide)

/-! ## Class 3: `D₀ = {4, 5, 6, 7, 14}`, `Y = 16`, `E = 9`, `W₀ = 856` -/

def D456714 : Finset ℕ := {4, 5, 6, 7, 14}

def L456714 : Finset (ℕ × ℕ) := [(4, 1), (5, 1), (6, 1), (7, 1), (14, 1)].toFinset

def pts456714 : List ℕ := [16, 25, 36, 49, 64, 125, 196, 216, 256, 343, 625, 855]

theorem D456714_ge : ∀ d ∈ D456714, 2 ≤ d := by decide

theorem D456714_nonempty : D456714.Nonempty := by decide

theorem sigma_456714 : ∑ d ∈ D456714, (d - 1 : ℚ)⁻¹ = 267 / 260 := by
  unfold D456714; norm_num

theorem B_456714 : ∑ d ∈ D456714, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 1567 / 260 := by
  unfold D456714; norm_num

theorem bound_456714 : ∀ p, p.1 ∈ D456714 → 1 ≤ p.2 → labelWeight p < 856 → p.2 < 5 :=
  bound_of_pow D456714_ge (by decide)

theorem labelsBelow_456714_16 : labelsBelow D456714 1 16 = L456714 := by
  rw [labelsBelow_trunc (Y := 16) bound_456714 (by decide) 16 (by decide) (by decide)]
  decide

theorem cap_456714 : ∑ q ∈ L456714, labelWeight q = 36 := by decide

theorem seed_456714_wit : ∀ n ∈ Finset.Icc 9 (∑ q ∈ L456714, labelWeight q - 9),
    ∃ u ∈ L456714.powerset, ∑ q ∈ u, labelWeight q = n := by decide

theorem weights_456714 : ∀ q ∈ truncRow D456714 5 856, 16 ≤ labelWeight q →
    labelWeight q ∈ pts456714 := by decide

theorem margin_456714 : ∀ w ∈ pts456714, 16 ≤ w ∧ w ≤ 856 ∧
    w + 2 * 9 ≤ (∑ q ∈ truncRow D456714 5 w, labelWeight q) + 1 := by decide

theorem W0_456714 :
    (∑ d ∈ D456714, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (9 : ℚ) - 1 ≤
      (856 : ℚ) * ((∑ d ∈ D456714, (d - 1 : ℚ)⁻¹) - 1) := by
  rw [B_456714, sigma_456714]; norm_num

/-- **Erdős 124 for `k = 1` and every tuple containing `{4, 5, 6, 7, 14}`.** -/
theorem erdos124_of_contains_456714 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({4, 5, 6, 7, 14} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  erdos124_of_seed_data (D₀ := D456714) (J := 5) (Y := 16) (W₀ := 856) (E := 9) (C := 36)
    (L := pts456714) (Lx := L456714)
    (fun d hd ↦ by have := hD d hd; omega) D456714_ge hsub D456714_nonempty
    bound_456714 (by decide) (by decide) (by decide)
    (by rw [sigma_456714]; norm_num) W0_456714
    labelsBelow_456714_16 seed_456714_wit cap_456714 (by decide) (by decide)
    weights_456714 margin_456714 (by decide) (by decide)

/-! ## Class 4: `D₀ = {4, 5, 6, 8, 12}`, `Y = 16`, `E = 8`, `W₀ = 1230` -/

def D456812 : Finset ℕ := {4, 5, 6, 8, 12}

def L456812 : Finset (ℕ × ℕ) := [(4, 1), (5, 1), (6, 1), (8, 1), (12, 1)].toFinset

def pts456812 : List ℕ := [16, 25, 36, 64, 125, 144, 216, 256, 512, 625, 1024, 1229]

theorem D456812_ge : ∀ d ∈ D456812, 2 ≤ d := by decide

theorem D456812_nonempty : D456812.Nonempty := by decide

theorem sigma_456812 : ∑ d ∈ D456812, (d - 1 : ℚ)⁻¹ = 4699 / 4620 := by
  unfold D456812; norm_num

theorem B_456812 : ∑ d ∈ D456812, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 27799 / 4620 := by
  unfold D456812; norm_num

theorem bound_456812 : ∀ p, p.1 ∈ D456812 → 1 ≤ p.2 → labelWeight p < 1230 → p.2 < 6 :=
  bound_of_pow D456812_ge (by decide)

theorem labelsBelow_456812_16 : labelsBelow D456812 1 16 = L456812 := by
  rw [labelsBelow_trunc (Y := 16) bound_456812 (by decide) 16 (by decide) (by decide)]
  decide

theorem cap_456812 : ∑ q ∈ L456812, labelWeight q = 35 := by decide

theorem seed_456812_wit : ∀ n ∈ Finset.Icc 8 (∑ q ∈ L456812, labelWeight q - 8),
    ∃ u ∈ L456812.powerset, ∑ q ∈ u, labelWeight q = n := by decide

theorem weights_456812 : ∀ q ∈ truncRow D456812 6 1230, 16 ≤ labelWeight q →
    labelWeight q ∈ pts456812 := by decide

theorem margin_456812 : ∀ w ∈ pts456812, 16 ≤ w ∧ w ≤ 1230 ∧
    w + 2 * 8 ≤ (∑ q ∈ truncRow D456812 6 w, labelWeight q) + 1 := by decide

theorem W0_456812 :
    (∑ d ∈ D456812, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (8 : ℚ) - 1 ≤
      (1230 : ℚ) * ((∑ d ∈ D456812, (d - 1 : ℚ)⁻¹) - 1) := by
  rw [B_456812, sigma_456812]; norm_num

/-- **Erdős 124 for `k = 1` and every tuple containing `{4, 5, 6, 8, 12}`.** -/
theorem erdos124_of_contains_456812 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({4, 5, 6, 8, 12} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  erdos124_of_seed_data (D₀ := D456812) (J := 6) (Y := 16) (W₀ := 1230) (E := 8) (C := 35)
    (L := pts456812) (Lx := L456812)
    (fun d hd ↦ by have := hD d hd; omega) D456812_ge hsub D456812_nonempty
    bound_456812 (by decide) (by decide) (by decide)
    (by rw [sigma_456812]; norm_num) W0_456812
    labelsBelow_456812_16 seed_456812_wit cap_456812 (by decide) (by decide)
    weights_456812 margin_456812 (by decide) (by decide)

/-! ## Class 5: `D₀ = {3, 5, 10, 11, 12}`, `Y = 25`, `E = 8`, `W₀ = 405` -/

def D35101112 : Finset ℕ := {3, 5, 10, 11, 12}

def L35101112 : Finset (ℕ × ℕ) :=
  [(3, 1), (3, 2), (5, 1), (10, 1), (11, 1), (12, 1)].toFinset

def pts35101112 : List ℕ := [25, 27, 81, 100, 121, 125, 144, 243, 404]

theorem D35101112_ge : ∀ d ∈ D35101112, 2 ≤ d := by decide

theorem D35101112_nonempty : D35101112.Nonempty := by decide

theorem sigma_35101112 : ∑ d ∈ D35101112, (d - 1 : ℚ)⁻¹ = 2083 / 1980 := by
  unfold D35101112; norm_num

theorem B_35101112 : ∑ d ∈ D35101112, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 11983 / 1980 := by
  unfold D35101112; norm_num

theorem bound_35101112 : ∀ p, p.1 ∈ D35101112 → 1 ≤ p.2 → labelWeight p < 405 → p.2 < 6 :=
  bound_of_pow D35101112_ge (by decide)

theorem labelsBelow_35101112_25 : labelsBelow D35101112 1 25 = L35101112 := by
  rw [labelsBelow_trunc (Y := 25) bound_35101112 (by decide) 25 (by decide) (by decide)]
  decide

theorem cap_35101112 : ∑ q ∈ L35101112, labelWeight q = 50 := by decide

theorem seed_35101112_wit : ∀ n ∈ Finset.Icc 8 (∑ q ∈ L35101112, labelWeight q - 8),
    ∃ u ∈ L35101112.powerset, ∑ q ∈ u, labelWeight q = n := by decide

theorem weights_35101112 : ∀ q ∈ truncRow D35101112 6 405, 25 ≤ labelWeight q →
    labelWeight q ∈ pts35101112 := by decide

theorem margin_35101112 : ∀ w ∈ pts35101112, 25 ≤ w ∧ w ≤ 405 ∧
    w + 2 * 8 ≤ (∑ q ∈ truncRow D35101112 6 w, labelWeight q) + 1 := by decide

theorem W0_35101112 :
    (∑ d ∈ D35101112, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (8 : ℚ) - 1 ≤
      (405 : ℚ) * ((∑ d ∈ D35101112, (d - 1 : ℚ)⁻¹) - 1) := by
  rw [B_35101112, sigma_35101112]; norm_num

/-- **Erdős 124 for `k = 1` and every tuple containing `{3, 5, 10, 11, 12}`.** -/
theorem erdos124_of_contains_35101112 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({3, 5, 10, 11, 12} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  erdos124_of_seed_data (D₀ := D35101112) (J := 6) (Y := 25) (W₀ := 405) (E := 8) (C := 50)
    (L := pts35101112) (Lx := L35101112)
    (fun d hd ↦ by have := hD d hd; omega) D35101112_ge hsub D35101112_nonempty
    bound_35101112 (by decide) (by decide) (by decide)
    (by rw [sigma_35101112]; norm_num) W0_35101112
    labelsBelow_35101112_25 seed_35101112_wit cap_35101112 (by decide) (by decide)
    weights_35101112 margin_35101112 (by decide) (by decide)

/-! ## Class 6: `D₀ = {3, 6, 8, 10, 12}`, `Y = 27`, `E = 8`, `W₀ = 469` -/

def D3681012 : Finset ℕ := {3, 6, 8, 10, 12}

def L3681012 : Finset (ℕ × ℕ) :=
  [(3, 1), (3, 2), (6, 1), (8, 1), (10, 1), (12, 1)].toFinset

def pts3681012 : List ℕ := [27, 36, 64, 81, 100, 144, 216, 243, 468]

theorem D3681012_ge : ∀ d ∈ D3681012, 2 ≤ d := by decide

theorem D3681012_nonempty : D3681012.Nonempty := by decide

theorem sigma_3681012 : ∑ d ∈ D3681012, (d - 1 : ℚ)⁻¹ = 7241 / 6930 := by
  unfold D3681012; norm_num

theorem B_3681012 : ∑ d ∈ D3681012, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 41891 / 6930 := by
  unfold D3681012; norm_num

theorem bound_3681012 : ∀ p, p.1 ∈ D3681012 → 1 ≤ p.2 → labelWeight p < 469 → p.2 < 6 :=
  bound_of_pow D3681012_ge (by decide)

theorem labelsBelow_3681012_27 : labelsBelow D3681012 1 27 = L3681012 := by
  rw [labelsBelow_trunc (Y := 27) bound_3681012 (by decide) 27 (by decide) (by decide)]
  decide

theorem cap_3681012 : ∑ q ∈ L3681012, labelWeight q = 48 := by decide

theorem seed_3681012_wit : ∀ n ∈ Finset.Icc 8 (∑ q ∈ L3681012, labelWeight q - 8),
    ∃ u ∈ L3681012.powerset, ∑ q ∈ u, labelWeight q = n := by decide

theorem weights_3681012 : ∀ q ∈ truncRow D3681012 6 469, 27 ≤ labelWeight q →
    labelWeight q ∈ pts3681012 := by decide

theorem margin_3681012 : ∀ w ∈ pts3681012, 27 ≤ w ∧ w ≤ 469 ∧
    w + 2 * 8 ≤ (∑ q ∈ truncRow D3681012 6 w, labelWeight q) + 1 := by decide

theorem W0_3681012 :
    (∑ d ∈ D3681012, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (8 : ℚ) - 1 ≤
      (469 : ℚ) * ((∑ d ∈ D3681012, (d - 1 : ℚ)⁻¹) - 1) := by
  rw [B_3681012, sigma_3681012]; norm_num

/-- **Erdős 124 for `k = 1` and every tuple containing `{3, 6, 8, 10, 12}`.** -/
theorem erdos124_of_contains_3681012 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({3, 6, 8, 10, 12} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  erdos124_of_seed_data (D₀ := D3681012) (J := 6) (Y := 27) (W₀ := 469) (E := 8) (C := 48)
    (L := pts3681012) (Lx := L3681012)
    (fun d hd ↦ by have := hD d hd; omega) D3681012_ge hsub D3681012_nonempty
    bound_3681012 (by decide) (by decide) (by decide)
    (by rw [sigma_3681012]; norm_num) W0_3681012
    labelsBelow_3681012_27 seed_3681012_wit cap_3681012 (by decide) (by decide)
    weights_3681012 margin_3681012 (by decide) (by decide)

end Erdos124.Paper.ClassG
