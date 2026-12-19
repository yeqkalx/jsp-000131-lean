import Erdos124.Paper.Sec27_Families
import Erdos124.Paper.Sec27_Criterion

/-!
# Section 27, class D: Erdős 124 for five more classes of tuples

This file proves the `k = 1` case of Erdős 124 for **five** infinite classes of tuples, all
obtained by instantiating the seed-plus-margin criterion
`Erdos124.Paper.Criterion.eventually_of_seed_family_capacity`:

| `D₀` | `k` | `Y` | `E` | `W₀` |
| --- | --- | --- | --- | --- |
| `{4, 5, 6, 8, 10}` | `1` | `16` | `8` | `564` |
| `{4, 5, 6, 8, 11}` | `1` | `16` | `8` | `803` |
| `{3, 4, 8, 10}` | `1` | `16` | `7` | `208` |
| `{4, 5, 7, 8, 10}` | `1` | `16` | `7` | `4789` |
| `{4, 6, 7, 9, 10, 11}` | `1` | `16` | `13` | `888` |

In every case the labels of `D₀` below the small cap `Y = 16` are at most six, so the seed cover
(`[E, C₀ − E]` inside the subset sums of those labels) is a single `decide` over `L.powerset`.
The finite margin obligation on `[Y, W₀)` is discharged by one `decide` over the explicit list of
check points, after truncating the exponent range to `J` (`truncRow`).

All the five proofs are instances of the single generic driver `erdos124_of_seed_data`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper.ClassD

open Erdos124
open Erdos124.Paper

/-! ## Generic helpers -/

/-- The label row of `D₀` below `M`, with the exponent range truncated to `< J`. -/
def truncRow (D₀ : Finset ℕ) (J M : ℕ) : Finset (ℕ × ℕ) :=
  (D₀ ×ˢ Finset.range J).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < M)

/-- If every label of weight below `W₀` has exponent below `J`, then for every `M ∈ [Y, W₀]` the
label row below `M` is the truncated row `truncRow D₀ J M`. -/
theorem labelsBelow_trunc {D₀ : Finset ℕ} {J Y W₀ : ℕ}
    (hbound : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < W₀ → p.2 < J)
    (hJY : J ≤ Y + 1) (M : ℕ) (hM₁ : Y ≤ M) (hM : M ≤ W₀) :
    labelsBelow D₀ 1 M = truncRow D₀ J M := by
  unfold truncRow
  exact labelsBelow_eq_of_range (fun p h1 h2 h3 ↦ hbound p h1 h2 (by omega)) (by omega)

/-- Exponent bound from a lower bound on the `J`-th powers. -/
theorem bound_of_pow {D₀ : Finset ℕ} {J W₀ : ℕ} (hD₀ : ∀ d ∈ D₀, 2 ≤ d)
    (hpow : ∀ d ∈ D₀, W₀ ≤ d ^ J) :
    ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < W₀ → p.2 < J := by
  intro p h1 _ h3
  by_contra h
  have hle : p.1 ^ J ≤ p.1 ^ p.2 :=
    Nat.pow_le_pow_right (by have := hD₀ p.1 h1; omega) (by omega)
  have := hpow p.1 h1
  unfold labelWeight at h3
  omega

/-- A bounded witness over `L.powerset` gives the seed hypothesis. -/
theorem seed_of_powerset {D₀ : Finset ℕ} {Y E : ℕ} {Lx : Finset (ℕ × ℕ)}
    (hL : labelsBelow D₀ 1 Y = Lx)
    (hwit : ∀ n ∈ Finset.Icc E (∑ q ∈ Lx, labelWeight q - E),
      ∃ u ∈ Lx.powerset, ∑ q ∈ u, labelWeight q = n) :
    ∀ n, E ≤ n → n + E ≤ ∑ q ∈ labelsBelow D₀ 1 Y, labelWeight q →
      ∃ u ⊆ labelsBelow D₀ 1 Y, ∑ q ∈ u, labelWeight q = n := by
  rw [hL]
  exact Erdos124.Paper.Criterion.cover_of_powerset_witness labelWeight Lx E hwit

/-- The finite margin obligation `hfin`, from the truncated rows. -/
theorem hfin_of_trunc {D₀ : Finset ℕ} {J Y W₀ E : ℕ} {L : List ℕ}
    (hbound : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < W₀ → p.2 < J)
    (hJY : J ≤ Y + 1) (hYW : Y ≤ W₀)
    (hweights : ∀ q ∈ truncRow D₀ J W₀, Y ≤ labelWeight q → labelWeight q ∈ L)
    (hmargin : ∀ w ∈ L, Y ≤ w ∧ w ≤ W₀ ∧
      w + 2 * E ≤ (∑ q ∈ truncRow D₀ J w, labelWeight q) + 1)
    (hYL : Y ∈ L) (hWL : W₀ - 1 ∈ L) :
    ∀ w : ℕ, Y ≤ w → w < W₀ →
      (w = Y ∨ w + 1 = W₀ ∨ ∃ q ∈ labelsBelow D₀ 1 W₀, labelWeight q = w) →
      w + 2 * E ≤ (∑ q ∈ labelsBelow D₀ 1 w, labelWeight q) + 1 := by
  intro w hw₁ hw₂ hjump
  have key : ∀ u : ℕ, Y ≤ u → u ≤ W₀ → u ∈ L →
      u + 2 * E ≤ (∑ q ∈ labelsBelow D₀ 1 u, labelWeight q) + 1 := by
    intro u hu₁ hu₂ huL
    rw [labelsBelow_trunc hbound hJY u hu₁ hu₂]
    exact (hmargin u huL).2.2
  have hwL : w ∈ L := by
    rcases hjump with hwY | hw | ⟨q, hq, hqw⟩
    · rw [hwY]; exact hYL
    · have hw' : w = W₀ - 1 := by omega
      rw [hw']; exact hWL
    · have hq' : q ∈ truncRow D₀ J W₀ := by
        rw [← labelsBelow_trunc hbound hJY W₀ hYW le_rfl]
        exact hq
      have := hweights q hq' (by omega)
      rwa [hqw] at this
  exact key w hw₁ (le_of_lt hw₂) hwL

/-- **The generic driver.**  All the numeric data of a class is collected here. -/
theorem erdos124_of_seed_data {D₀ D : Finset ℕ} {J Y W₀ E C : ℕ} {L : List ℕ}
    {Lx : Finset (ℕ × ℕ)}
    (hD : ∀ d ∈ D, 2 ≤ d) (hD₀ : ∀ d ∈ D₀, 2 ≤ d) (hsub : D₀ ⊆ D) (hne : D₀.Nonempty)
    (hbound : ∀ p, p.1 ∈ D₀ → 1 ≤ p.2 → labelWeight p < W₀ → p.2 < J)
    (hJY : J ≤ Y + 1) (hYW : Y ≤ W₀) (hW₁ : 1 ≤ W₀)
    (hσ : 1 < ∑ d ∈ D₀, (d - 1 : ℚ)⁻¹)
    (hW₀ : (∑ d ∈ D₀, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (E : ℚ) - 1 ≤
      (W₀ : ℚ) * ((∑ d ∈ D₀, (d - 1 : ℚ)⁻¹) - 1))
    (hL : labelsBelow D₀ 1 Y = Lx)
    (hwit : ∀ n ∈ Finset.Icc E (∑ q ∈ Lx, labelWeight q - E),
      ∃ u ∈ Lx.powerset, ∑ q ∈ u, labelWeight q = n)
    (hC : ∑ q ∈ Lx, labelWeight q = C) (hEC : E ≤ C) (hgapC : Y + 2 * E ≤ C + 2)
    (hweights : ∀ q ∈ truncRow D₀ J W₀, Y ≤ labelWeight q → labelWeight q ∈ L)
    (hmargin : ∀ w ∈ L, Y ≤ w ∧ w ≤ W₀ ∧
      w + 2 * E ≤ (∑ q ∈ truncRow D₀ J w, labelWeight q) + 1)
    (hYL : Y ∈ L) (hWL : W₀ - 1 ∈ L) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  refine Erdos124.Paper.Criterion.eventually_of_seed_family_capacity
    hD hD₀ hsub hne 1 E Y W₀ ?_ ?_ ?_ hσ hW₁ hW₀ ?_
  · rw [hL, hC]; exact hEC
  · exact seed_of_powerset hL hwit
  · rw [hL, hC]; exact hgapC
  · exact hfin_of_trunc hbound hJY hYW hweights hmargin hYL hWL

/-! ## Class 1: `D₀ = {4, 5, 6, 8, 10}`, `Y = 16`, `E = 8`, `W₀ = 564` -/

def D456810 : Finset ℕ := {4, 5, 6, 8, 10}

def L456810 : Finset (ℕ × ℕ) := [(4, 1), (5, 1), (6, 1), (8, 1), (10, 1)].toFinset

def pts456810 : List ℕ := [16, 25, 36, 64, 100, 125, 216, 256, 512, 563]

theorem D456810_ge : ∀ d ∈ D456810, 2 ≤ d := by decide

theorem D456810_nonempty : D456810.Nonempty := by decide

theorem sigma_456810 : ∑ d ∈ D456810, (d - 1 : ℚ)⁻¹ = 1307 / 1260 := by
  unfold D456810; norm_num

theorem B_456810 : ∑ d ∈ D456810, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 7607 / 1260 := by
  unfold D456810; norm_num

theorem bound_456810 : ∀ p, p.1 ∈ D456810 → 1 ≤ p.2 → labelWeight p < 564 → p.2 < 5 :=
  bound_of_pow D456810_ge (by decide)

theorem labelsBelow_456810_16 : labelsBelow D456810 1 16 = L456810 := by
  rw [labelsBelow_trunc (Y := 16) bound_456810 (by decide) 16 (by decide) (by decide)]
  decide

theorem cap_456810 : ∑ q ∈ L456810, labelWeight q = 33 := by decide

theorem seed_456810_wit : ∀ n ∈ Finset.Icc 8 (∑ q ∈ L456810, labelWeight q - 8),
    ∃ u ∈ L456810.powerset, ∑ q ∈ u, labelWeight q = n := by decide

theorem weights_456810 : ∀ q ∈ truncRow D456810 5 564, 16 ≤ labelWeight q →
    labelWeight q ∈ pts456810 := by decide

theorem margin_456810 : ∀ w ∈ pts456810, 16 ≤ w ∧ w ≤ 564 ∧
    w + 2 * 8 ≤ (∑ q ∈ truncRow D456810 5 w, labelWeight q) + 1 := by decide

theorem W0_456810 :
    (∑ d ∈ D456810, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (8 : ℚ) - 1 ≤
      (564 : ℚ) * ((∑ d ∈ D456810, (d - 1 : ℚ)⁻¹) - 1) := by
  rw [B_456810, sigma_456810]; norm_num

/-- **Erdős 124 for `k = 1` and every tuple containing `{4, 5, 6, 8, 10}`.** -/
theorem erdos124_of_contains_4568_10 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({4, 5, 6, 8, 10} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  erdos124_of_seed_data (D₀ := D456810) (J := 5) (Y := 16) (W₀ := 564) (E := 8) (C := 33)
    (L := pts456810) (Lx := L456810)
    (fun d hd ↦ by have := hD d hd; omega) D456810_ge hsub D456810_nonempty
    bound_456810 (by decide) (by decide) (by decide)
    (by rw [sigma_456810]; norm_num) W0_456810
    labelsBelow_456810_16 seed_456810_wit cap_456810 (by decide) (by decide)
    weights_456810 margin_456810 (by decide) (by decide)

/-! ## Class 2: `D₀ = {4, 5, 6, 8, 11}`, `Y = 16`, `E = 8`, `W₀ = 803` -/

def D456811 : Finset ℕ := {4, 5, 6, 8, 11}

def L456811 : Finset (ℕ × ℕ) := [(4, 1), (5, 1), (6, 1), (8, 1), (11, 1)].toFinset

def pts456811 : List ℕ := [16, 25, 36, 64, 121, 125, 216, 256, 512, 625, 802]

theorem D456811_ge : ∀ d ∈ D456811, 2 ≤ d := by decide

theorem D456811_nonempty : D456811.Nonempty := by decide

theorem sigma_456811 : ∑ d ∈ D456811, (d - 1 : ℚ)⁻¹ = 431 / 420 := by
  unfold D456811; norm_num

theorem B_456811 : ∑ d ∈ D456811, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 2531 / 420 := by
  unfold D456811; norm_num

theorem bound_456811 : ∀ p, p.1 ∈ D456811 → 1 ≤ p.2 → labelWeight p < 803 → p.2 < 5 :=
  bound_of_pow D456811_ge (by decide)

theorem labelsBelow_456811_16 : labelsBelow D456811 1 16 = L456811 := by
  rw [labelsBelow_trunc (Y := 16) bound_456811 (by decide) 16 (by decide) (by decide)]
  decide

theorem cap_456811 : ∑ q ∈ L456811, labelWeight q = 34 := by decide

theorem seed_456811_wit : ∀ n ∈ Finset.Icc 8 (∑ q ∈ L456811, labelWeight q - 8),
    ∃ u ∈ L456811.powerset, ∑ q ∈ u, labelWeight q = n := by decide

theorem weights_456811 : ∀ q ∈ truncRow D456811 5 803, 16 ≤ labelWeight q →
    labelWeight q ∈ pts456811 := by decide

theorem margin_456811 : ∀ w ∈ pts456811, 16 ≤ w ∧ w ≤ 803 ∧
    w + 2 * 8 ≤ (∑ q ∈ truncRow D456811 5 w, labelWeight q) + 1 := by decide

theorem W0_456811 :
    (∑ d ∈ D456811, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (8 : ℚ) - 1 ≤
      (803 : ℚ) * ((∑ d ∈ D456811, (d - 1 : ℚ)⁻¹) - 1) := by
  rw [B_456811, sigma_456811]; norm_num

/-- **Erdős 124 for `k = 1` and every tuple containing `{4, 5, 6, 8, 11}`.** -/
theorem erdos124_of_contains_4568_11 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({4, 5, 6, 8, 11} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  erdos124_of_seed_data (D₀ := D456811) (J := 5) (Y := 16) (W₀ := 803) (E := 8) (C := 34)
    (L := pts456811) (Lx := L456811)
    (fun d hd ↦ by have := hD d hd; omega) D456811_ge hsub D456811_nonempty
    bound_456811 (by decide) (by decide) (by decide)
    (by rw [sigma_456811]; norm_num) W0_456811
    labelsBelow_456811_16 seed_456811_wit cap_456811 (by decide) (by decide)
    weights_456811 margin_456811 (by decide) (by decide)

/-! ## Class 3: `D₀ = {3, 4, 8, 10}`, `Y = 16`, `E = 7`, `W₀ = 208` -/

def D34810 : Finset ℕ := {3, 4, 8, 10}

def L34810 : Finset (ℕ × ℕ) := [(3, 1), (3, 2), (4, 1), (8, 1), (10, 1)].toFinset

def pts34810 : List ℕ := [16, 27, 64, 81, 100, 207]

theorem D34810_ge : ∀ d ∈ D34810, 2 ≤ d := by decide

theorem D34810_nonempty : D34810.Nonempty := by decide

theorem sigma_34810 : ∑ d ∈ D34810, (d - 1 : ℚ)⁻¹ = 137 / 126 := by
  unfold D34810; norm_num

theorem B_34810 : ∑ d ∈ D34810, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 641 / 126 := by
  unfold D34810; norm_num

theorem bound_34810 : ∀ p, p.1 ∈ D34810 → 1 ≤ p.2 → labelWeight p < 208 → p.2 < 5 :=
  bound_of_pow D34810_ge (by decide)

theorem labelsBelow_34810_16 : labelsBelow D34810 1 16 = L34810 := by
  rw [labelsBelow_trunc (Y := 16) bound_34810 (by decide) 16 (by decide) (by decide)]
  decide

theorem cap_34810 : ∑ q ∈ L34810, labelWeight q = 34 := by decide

theorem seed_34810_wit : ∀ n ∈ Finset.Icc 7 (∑ q ∈ L34810, labelWeight q - 7),
    ∃ u ∈ L34810.powerset, ∑ q ∈ u, labelWeight q = n := by decide

theorem weights_34810 : ∀ q ∈ truncRow D34810 5 208, 16 ≤ labelWeight q →
    labelWeight q ∈ pts34810 := by decide

theorem margin_34810 : ∀ w ∈ pts34810, 16 ≤ w ∧ w ≤ 208 ∧
    w + 2 * 7 ≤ (∑ q ∈ truncRow D34810 5 w, labelWeight q) + 1 := by decide

theorem W0_34810 :
    (∑ d ∈ D34810, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (7 : ℚ) - 1 ≤
      (208 : ℚ) * ((∑ d ∈ D34810, (d - 1 : ℚ)⁻¹) - 1) := by
  rw [B_34810, sigma_34810]; norm_num

/-- **Erdős 124 for `k = 1` and every tuple containing `{3, 4, 8, 10}`.** -/
theorem erdos124_of_contains_34810 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({3, 4, 8, 10} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  erdos124_of_seed_data (D₀ := D34810) (J := 5) (Y := 16) (W₀ := 208) (E := 7) (C := 34)
    (L := pts34810) (Lx := L34810)
    (fun d hd ↦ by have := hD d hd; omega) D34810_ge hsub D34810_nonempty
    bound_34810 (by decide) (by decide) (by decide)
    (by rw [sigma_34810]; norm_num) W0_34810
    labelsBelow_34810_16 seed_34810_wit cap_34810 (by decide) (by decide)
    weights_34810 margin_34810 (by decide) (by decide)

/-! ## Class 4: `D₀ = {4, 5, 7, 8, 10}`, `Y = 16`, `E = 7`, `W₀ = 4789` -/

def D457810 : Finset ℕ := {4, 5, 7, 8, 10}

def L457810 : Finset (ℕ × ℕ) := [(4, 1), (5, 1), (7, 1), (8, 1), (10, 1)].toFinset

def pts457810 : List ℕ :=
  [16, 25, 49, 64, 100, 125, 256, 343, 512, 625, 1000, 1024, 2401, 3125, 4096, 4788]

theorem D457810_ge : ∀ d ∈ D457810, 2 ≤ d := by decide

theorem D457810_nonempty : D457810.Nonempty := by decide

theorem sigma_457810 : ∑ d ∈ D457810, (d - 1 : ℚ)⁻¹ = 253 / 252 := by
  unfold D457810; norm_num

theorem B_457810 : ∑ d ∈ D457810, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 1513 / 252 := by
  unfold D457810; norm_num

theorem bound_457810 : ∀ p, p.1 ∈ D457810 → 1 ≤ p.2 → labelWeight p < 4789 → p.2 < 7 :=
  bound_of_pow D457810_ge (by decide)

theorem labelsBelow_457810_16 : labelsBelow D457810 1 16 = L457810 := by
  rw [labelsBelow_trunc (Y := 16) bound_457810 (by decide) 16 (by decide) (by decide)]
  decide

theorem cap_457810 : ∑ q ∈ L457810, labelWeight q = 34 := by decide

theorem seed_457810_wit : ∀ n ∈ Finset.Icc 7 (∑ q ∈ L457810, labelWeight q - 7),
    ∃ u ∈ L457810.powerset, ∑ q ∈ u, labelWeight q = n := by decide

theorem weights_457810 : ∀ q ∈ truncRow D457810 7 4789, 16 ≤ labelWeight q →
    labelWeight q ∈ pts457810 := by decide

theorem margin_457810 : ∀ w ∈ pts457810, 16 ≤ w ∧ w ≤ 4789 ∧
    w + 2 * 7 ≤ (∑ q ∈ truncRow D457810 7 w, labelWeight q) + 1 := by decide

theorem W0_457810 :
    (∑ d ∈ D457810, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (7 : ℚ) - 1 ≤
      (4789 : ℚ) * ((∑ d ∈ D457810, (d - 1 : ℚ)⁻¹) - 1) := by
  rw [B_457810, sigma_457810]; norm_num

/-- **Erdős 124 for `k = 1` and every tuple containing `{4, 5, 7, 8, 10}`.** -/
theorem erdos124_of_contains_457810 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({4, 5, 7, 8, 10} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  erdos124_of_seed_data (D₀ := D457810) (J := 7) (Y := 16) (W₀ := 4789) (E := 7) (C := 34)
    (L := pts457810) (Lx := L457810)
    (fun d hd ↦ by have := hD d hd; omega) D457810_ge hsub D457810_nonempty
    bound_457810 (by decide) (by decide) (by decide)
    (by rw [sigma_457810]; norm_num) W0_457810
    labelsBelow_457810_16 seed_457810_wit cap_457810 (by decide) (by decide)
    weights_457810 margin_457810 (by decide) (by decide)

/-! ## Class 5: `D₀ = {4, 6, 7, 9, 10, 11}`, `Y = 16`, `E = 13`, `W₀ = 888` -/

def D46791011 : Finset ℕ := {4, 6, 7, 9, 10, 11}

def L46791011 : Finset (ℕ × ℕ) :=
  [(4, 1), (6, 1), (7, 1), (9, 1), (10, 1), (11, 1)].toFinset

def pts46791011 : List ℕ := [16, 36, 49, 64, 81, 100, 121, 216, 256, 343, 729, 887]

theorem D46791011_ge : ∀ d ∈ D46791011, 2 ≤ d := by decide

theorem D46791011_nonempty : D46791011.Nonempty := by decide

theorem sigma_46791011 : ∑ d ∈ D46791011, (d - 1 : ℚ)⁻¹ = 373 / 360 := by
  unfold D46791011; norm_num

theorem B_46791011 : ∑ d ∈ D46791011, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 2533 / 360 := by
  unfold D46791011; norm_num

theorem bound_46791011 : ∀ p, p.1 ∈ D46791011 → 1 ≤ p.2 → labelWeight p < 888 → p.2 < 5 :=
  bound_of_pow D46791011_ge (by decide)

theorem labelsBelow_46791011_16 : labelsBelow D46791011 1 16 = L46791011 := by
  rw [labelsBelow_trunc (Y := 16) bound_46791011 (by decide) 16 (by decide) (by decide)]
  decide

theorem cap_46791011 : ∑ q ∈ L46791011, labelWeight q = 47 := by decide

theorem seed_46791011_wit : ∀ n ∈ Finset.Icc 13 (∑ q ∈ L46791011, labelWeight q - 13),
    ∃ u ∈ L46791011.powerset, ∑ q ∈ u, labelWeight q = n := by decide

theorem weights_46791011 : ∀ q ∈ truncRow D46791011 5 888, 16 ≤ labelWeight q →
    labelWeight q ∈ pts46791011 := by decide

theorem margin_46791011 : ∀ w ∈ pts46791011, 16 ≤ w ∧ w ≤ 888 ∧
    w + 2 * 13 ≤ (∑ q ∈ truncRow D46791011 5 w, labelWeight q) + 1 := by decide

theorem W0_46791011 :
    (∑ d ∈ D46791011, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (13 : ℚ) - 1 ≤
      (888 : ℚ) * ((∑ d ∈ D46791011, (d - 1 : ℚ)⁻¹) - 1) := by
  rw [B_46791011, sigma_46791011]; norm_num

/-- **Erdős 124 for `k = 1` and every tuple containing `{4, 6, 7, 9, 10, 11}`.** -/
theorem erdos124_of_contains_46791011 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({4, 6, 7, 9, 10, 11} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 :=
  erdos124_of_seed_data (D₀ := D46791011) (J := 5) (Y := 16) (W₀ := 888) (E := 13) (C := 47)
    (L := pts46791011) (Lx := L46791011)
    (fun d hd ↦ by have := hD d hd; omega) D46791011_ge hsub D46791011_nonempty
    bound_46791011 (by decide) (by decide) (by decide)
    (by rw [sigma_46791011]; norm_num) W0_46791011
    labelsBelow_46791011_16 seed_46791011_wit cap_46791011 (by decide) (by decide)
    weights_46791011 margin_46791011 (by decide) (by decide)

end Erdos124.Paper.ClassD
