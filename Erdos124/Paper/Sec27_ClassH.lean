import Erdos124.Paper.Sec27_ClassD

/-!
# Section 27, class H: Erdős 124 for five more classes of tuples

This file proves the `k = 1` case of Erdős 124 for **five** infinite classes of tuples, all obtained
by instantiating the generic driver `Erdos124.Paper.ClassD.erdos124_of_seed_data`:

| `D₀` | `k` | `Y` | `E` | `C₀` | `W₀` | `J` |
| --- | --- | --- | --- | --- | --- | --- |
| `{4, 5, 6, 7, 9}` | `1` | `25` | `9` | `47` | `308` | `5` |
| `{3, 6, 9, 10, 11}` | `1` | `27` | `9` | `48` | `638` | `6` |
| `{3, 5, 9, 10, 11}` | `1` | `25` | `8` | `47` | `245` | `6` |
| `{3, 6, 8, 10, 11}` | `1` | `27` | `8` | `47` | `391` | `6` |
| `{4, 5, 8, 9, 10, 11}` | `1` | `16` | `8` | `47` | `355` | `5` |

In every case the labels of `D₀` below the cap `Y` are exactly six, so the seed cover
(`[E, C₀ − E]` inside the subset sums of those labels) is a single `decide` over `L.powerset`
(64 subsets).  The finite margin obligation on `[Y, W₀)` is discharged by one `decide` over the
explicit list of check points, after truncating the exponent range to `J` (`truncRow`).

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.ClassH

open Erdos124
open Erdos124.Paper
open Erdos124.Paper.ClassD

/-! ## Class 1: `D₀ = {4, 5, 6, 7, 9}`, `Y = 25`, `E = 9`, `W₀ = 308` -/

def DH1 : Finset ℕ := {4, 5, 6, 7, 9}

def LH1 : Finset (ℕ × ℕ) := [(4, 1), (4, 2), (5, 1), (6, 1), (7, 1), (9, 1)].toFinset

def ptsH1 : List ℕ := [25, 36, 49, 64, 81, 125, 216, 256, 307]

theorem DH1_ge : ∀ d ∈ DH1, 2 ≤ d := by decide

theorem DH1_nonempty : DH1.Nonempty := by decide

theorem sigma_H1 : ∑ d ∈ DH1, (d - 1 : ℚ)⁻¹ = 43 / 40 := by
  unfold DH1; norm_num

theorem B_H1 : ∑ d ∈ DH1, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 243 / 40 := by
  unfold DH1; norm_num

theorem bound_H1 : ∀ p, p.1 ∈ DH1 → 1 ≤ p.2 → labelWeight p < 308 → p.2 < 5 :=
  bound_of_pow DH1_ge (by decide)

theorem labelsBelow_H1 : labelsBelow DH1 1 25 = LH1 := by
  rw [labelsBelow_trunc (Y := 25) bound_H1 (by decide) 25 (by decide) (by decide)]
  decide

theorem cap_H1 : ∑ q ∈ LH1, labelWeight q = 47 := by decide

theorem seed_H1_wit : ∀ n ∈ Finset.Icc 9 (∑ q ∈ LH1, labelWeight q - 9),
    ∃ u ∈ LH1.powerset, ∑ q ∈ u, labelWeight q = n := by decide

theorem weights_H1 : ∀ q ∈ truncRow DH1 5 308, 25 ≤ labelWeight q → labelWeight q ∈ ptsH1 := by
  decide

theorem margin_H1 : ∀ w ∈ ptsH1, 25 ≤ w ∧ w ≤ 308 ∧
    w + 2 * 9 ≤ (∑ q ∈ truncRow DH1 5 w, labelWeight q) + 1 := by decide

theorem W0_H1 :
    (∑ d ∈ DH1, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (9 : ℚ) - 1 ≤
      (308 : ℚ) * ((∑ d ∈ DH1, (d - 1 : ℚ)⁻¹) - 1) := by
  rw [B_H1, sigma_H1]; norm_num

/-- **Erdős 124 for `k = 1` and every tuple containing `{4, 5, 6, 7, 9}`.** -/
theorem erdos124_of_contains_45679 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({4, 5, 6, 7, 9} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  erdos124_of_seed_data (D₀ := DH1) (J := 5) (Y := 25) (W₀ := 308) (E := 9) (C := 47)
    (L := ptsH1) (Lx := LH1)
    (fun d hd ↦ by have := hD d hd; omega) DH1_ge hsub DH1_nonempty
    bound_H1 (by decide) (by decide) (by decide)
    (by rw [sigma_H1]; norm_num) W0_H1
    labelsBelow_H1 seed_H1_wit cap_H1 (by decide) (by decide)
    weights_H1 margin_H1 (by decide) (by decide)

/-! ## Class 2: `D₀ = {3, 6, 9, 10, 11}`, `Y = 27`, `E = 9`, `W₀ = 638` -/

def DH2 : Finset ℕ := {3, 6, 9, 10, 11}

def LH2 : Finset (ℕ × ℕ) := [(3, 1), (3, 2), (6, 1), (9, 1), (10, 1), (11, 1)].toFinset

def ptsH2 : List ℕ := [27, 36, 81, 100, 121, 216, 243, 637]

theorem DH2_ge : ∀ d ∈ DH2, 2 ≤ d := by decide

theorem DH2_nonempty : DH2.Nonempty := by decide

theorem sigma_H2 : ∑ d ∈ DH2, (d - 1 : ℚ)⁻¹ = 373 / 360 := by
  unfold DH2; norm_num

theorem B_H2 : ∑ d ∈ DH2, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 2173 / 360 := by
  unfold DH2; norm_num

theorem bound_H2 : ∀ p, p.1 ∈ DH2 → 1 ≤ p.2 → labelWeight p < 638 → p.2 < 6 :=
  bound_of_pow DH2_ge (by decide)

theorem labelsBelow_H2 : labelsBelow DH2 1 27 = LH2 := by
  rw [labelsBelow_trunc (Y := 27) bound_H2 (by decide) 27 (by decide) (by decide)]
  decide

theorem cap_H2 : ∑ q ∈ LH2, labelWeight q = 48 := by decide

theorem seed_H2_wit : ∀ n ∈ Finset.Icc 9 (∑ q ∈ LH2, labelWeight q - 9),
    ∃ u ∈ LH2.powerset, ∑ q ∈ u, labelWeight q = n := by decide

theorem weights_H2 : ∀ q ∈ truncRow DH2 6 638, 27 ≤ labelWeight q → labelWeight q ∈ ptsH2 := by
  decide

theorem margin_H2 : ∀ w ∈ ptsH2, 27 ≤ w ∧ w ≤ 638 ∧
    w + 2 * 9 ≤ (∑ q ∈ truncRow DH2 6 w, labelWeight q) + 1 := by decide

theorem W0_H2 :
    (∑ d ∈ DH2, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (9 : ℚ) - 1 ≤
      (638 : ℚ) * ((∑ d ∈ DH2, (d - 1 : ℚ)⁻¹) - 1) := by
  rw [B_H2, sigma_H2]; norm_num

/-- **Erdős 124 for `k = 1` and every tuple containing `{3, 6, 9, 10, 11}`.** -/
theorem erdos124_of_contains_3691011 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({3, 6, 9, 10, 11} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  erdos124_of_seed_data (D₀ := DH2) (J := 6) (Y := 27) (W₀ := 638) (E := 9) (C := 48)
    (L := ptsH2) (Lx := LH2)
    (fun d hd ↦ by have := hD d hd; omega) DH2_ge hsub DH2_nonempty
    bound_H2 (by decide) (by decide) (by decide)
    (by rw [sigma_H2]; norm_num) W0_H2
    labelsBelow_H2 seed_H2_wit cap_H2 (by decide) (by decide)
    weights_H2 margin_H2 (by decide) (by decide)

/-! ## Class 3: `D₀ = {3, 5, 9, 10, 11}`, `Y = 25`, `E = 8`, `W₀ = 245` -/

def DH3 : Finset ℕ := {3, 5, 9, 10, 11}

def LH3 : Finset (ℕ × ℕ) := [(3, 1), (3, 2), (5, 1), (9, 1), (10, 1), (11, 1)].toFinset

def ptsH3 : List ℕ := [25, 27, 81, 100, 121, 125, 243, 244]

theorem DH3_ge : ∀ d ∈ DH3, 2 ≤ d := by decide

theorem DH3_nonempty : DH3.Nonempty := by decide

theorem sigma_H3 : ∑ d ∈ DH3, (d - 1 : ℚ)⁻¹ = 391 / 360 := by
  unfold DH3; norm_num

theorem B_H3 : ∑ d ∈ DH3, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 2191 / 360 := by
  unfold DH3; norm_num

theorem bound_H3 : ∀ p, p.1 ∈ DH3 → 1 ≤ p.2 → labelWeight p < 245 → p.2 < 6 :=
  bound_of_pow DH3_ge (by decide)

theorem labelsBelow_H3 : labelsBelow DH3 1 25 = LH3 := by
  rw [labelsBelow_trunc (Y := 25) bound_H3 (by decide) 25 (by decide) (by decide)]
  decide

theorem cap_H3 : ∑ q ∈ LH3, labelWeight q = 47 := by decide

theorem seed_H3_wit : ∀ n ∈ Finset.Icc 8 (∑ q ∈ LH3, labelWeight q - 8),
    ∃ u ∈ LH3.powerset, ∑ q ∈ u, labelWeight q = n := by decide

theorem weights_H3 : ∀ q ∈ truncRow DH3 6 245, 25 ≤ labelWeight q → labelWeight q ∈ ptsH3 := by
  decide

theorem margin_H3 : ∀ w ∈ ptsH3, 25 ≤ w ∧ w ≤ 245 ∧
    w + 2 * 8 ≤ (∑ q ∈ truncRow DH3 6 w, labelWeight q) + 1 := by decide

theorem W0_H3 :
    (∑ d ∈ DH3, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (8 : ℚ) - 1 ≤
      (245 : ℚ) * ((∑ d ∈ DH3, (d - 1 : ℚ)⁻¹) - 1) := by
  rw [B_H3, sigma_H3]; norm_num

/-- **Erdős 124 for `k = 1` and every tuple containing `{3, 5, 9, 10, 11}`.** -/
theorem erdos124_of_contains_3591011 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({3, 5, 9, 10, 11} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  erdos124_of_seed_data (D₀ := DH3) (J := 6) (Y := 25) (W₀ := 245) (E := 8) (C := 47)
    (L := ptsH3) (Lx := LH3)
    (fun d hd ↦ by have := hD d hd; omega) DH3_ge hsub DH3_nonempty
    bound_H3 (by decide) (by decide) (by decide)
    (by rw [sigma_H3]; norm_num) W0_H3
    labelsBelow_H3 seed_H3_wit cap_H3 (by decide) (by decide)
    weights_H3 margin_H3 (by decide) (by decide)

/-! ## Class 4: `D₀ = {3, 6, 8, 10, 11}`, `Y = 27`, `E = 8`, `W₀ = 391` -/

def DH4 : Finset ℕ := {3, 6, 8, 10, 11}

def LH4 : Finset (ℕ × ℕ) := [(3, 1), (3, 2), (6, 1), (8, 1), (10, 1), (11, 1)].toFinset

def ptsH4 : List ℕ := [27, 36, 64, 81, 100, 121, 216, 243, 390]

theorem DH4_ge : ∀ d ∈ DH4, 2 ≤ d := by decide

theorem DH4_nonempty : DH4.Nonempty := by decide

theorem sigma_H4 : ∑ d ∈ DH4, (d - 1 : ℚ)⁻¹ = 332 / 315 := by
  unfold DH4; norm_num

theorem B_H4 : ∑ d ∈ DH4, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 1907 / 315 := by
  unfold DH4; norm_num

theorem bound_H4 : ∀ p, p.1 ∈ DH4 → 1 ≤ p.2 → labelWeight p < 391 → p.2 < 6 :=
  bound_of_pow DH4_ge (by decide)

theorem labelsBelow_H4 : labelsBelow DH4 1 27 = LH4 := by
  rw [labelsBelow_trunc (Y := 27) bound_H4 (by decide) 27 (by decide) (by decide)]
  decide

theorem cap_H4 : ∑ q ∈ LH4, labelWeight q = 47 := by decide

theorem seed_H4_wit : ∀ n ∈ Finset.Icc 8 (∑ q ∈ LH4, labelWeight q - 8),
    ∃ u ∈ LH4.powerset, ∑ q ∈ u, labelWeight q = n := by decide

theorem weights_H4 : ∀ q ∈ truncRow DH4 6 391, 27 ≤ labelWeight q → labelWeight q ∈ ptsH4 := by
  decide

theorem margin_H4 : ∀ w ∈ ptsH4, 27 ≤ w ∧ w ≤ 391 ∧
    w + 2 * 8 ≤ (∑ q ∈ truncRow DH4 6 w, labelWeight q) + 1 := by decide

theorem W0_H4 :
    (∑ d ∈ DH4, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (8 : ℚ) - 1 ≤
      (391 : ℚ) * ((∑ d ∈ DH4, (d - 1 : ℚ)⁻¹) - 1) := by
  rw [B_H4, sigma_H4]; norm_num

/-- **Erdős 124 for `k = 1` and every tuple containing `{3, 6, 8, 10, 11}`.** -/
theorem erdos124_of_contains_3681011 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({3, 6, 8, 10, 11} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  erdos124_of_seed_data (D₀ := DH4) (J := 6) (Y := 27) (W₀ := 391) (E := 8) (C := 47)
    (L := ptsH4) (Lx := LH4)
    (fun d hd ↦ by have := hD d hd; omega) DH4_ge hsub DH4_nonempty
    bound_H4 (by decide) (by decide) (by decide)
    (by rw [sigma_H4]; norm_num) W0_H4
    labelsBelow_H4 seed_H4_wit cap_H4 (by decide) (by decide)
    weights_H4 margin_H4 (by decide) (by decide)

/-! ## Class 5: `D₀ = {4, 5, 8, 9, 10, 11}`, `Y = 16`, `E = 8`, `W₀ = 355` -/

def DH5 : Finset ℕ := {4, 5, 8, 9, 10, 11}

def LH5 : Finset (ℕ × ℕ) := [(4, 1), (5, 1), (8, 1), (9, 1), (10, 1), (11, 1)].toFinset

def ptsH5 : List ℕ := [16, 25, 64, 81, 100, 121, 125, 256, 354]

theorem DH5_ge : ∀ d ∈ DH5, 2 ≤ d := by decide

theorem DH5_nonempty : DH5.Nonempty := by decide

theorem sigma_H5 : ∑ d ∈ DH5, (d - 1 : ℚ)⁻¹ = 2677 / 2520 := by
  unfold DH5; norm_num

theorem B_H5 : ∑ d ∈ DH5, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 17797 / 2520 := by
  unfold DH5; norm_num

theorem bound_H5 : ∀ p, p.1 ∈ DH5 → 1 ≤ p.2 → labelWeight p < 355 → p.2 < 5 :=
  bound_of_pow DH5_ge (by decide)

theorem labelsBelow_H5 : labelsBelow DH5 1 16 = LH5 := by
  rw [labelsBelow_trunc (Y := 16) bound_H5 (by decide) 16 (by decide) (by decide)]
  decide

theorem cap_H5 : ∑ q ∈ LH5, labelWeight q = 47 := by decide

theorem seed_H5_wit : ∀ n ∈ Finset.Icc 8 (∑ q ∈ LH5, labelWeight q - 8),
    ∃ u ∈ LH5.powerset, ∑ q ∈ u, labelWeight q = n := by decide

theorem weights_H5 : ∀ q ∈ truncRow DH5 5 355, 16 ≤ labelWeight q → labelWeight q ∈ ptsH5 := by
  decide

theorem margin_H5 : ∀ w ∈ ptsH5, 16 ≤ w ∧ w ≤ 355 ∧
    w + 2 * 8 ≤ (∑ q ∈ truncRow DH5 5 w, labelWeight q) + 1 := by decide

theorem W0_H5 :
    (∑ d ∈ DH5, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (8 : ℚ) - 1 ≤
      (355 : ℚ) * ((∑ d ∈ DH5, (d - 1 : ℚ)⁻¹) - 1) := by
  rw [B_H5, sigma_H5]; norm_num

/-- **Erdős 124 for `k = 1` and every tuple containing `{4, 5, 8, 9, 10, 11}`.** -/
theorem erdos124_of_contains_45891011 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({4, 5, 8, 9, 10, 11} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  erdos124_of_seed_data (D₀ := DH5) (J := 5) (Y := 16) (W₀ := 355) (E := 8) (C := 47)
    (L := ptsH5) (Lx := LH5)
    (fun d hd ↦ by have := hD d hd; omega) DH5_ge hsub DH5_nonempty
    bound_H5 (by decide) (by decide) (by decide)
    (by rw [sigma_H5]; norm_num) W0_H5
    labelsBelow_H5 seed_H5_wit cap_H5 (by decide) (by decide)
    weights_H5 margin_H5 (by decide) (by decide)

end Erdos124.Paper.ClassH
