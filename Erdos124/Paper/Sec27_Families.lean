import Erdos124.Propagation

/-!
# Section 27: unconditional positive-cutoff theorems for concrete families

This file proves the Erdős 124 statement with cutoff `k = 1` for three concrete families:

* `erdos124_ne_zero_of_3456` — `D = {3, 4, 5, 6}`;
* `erdos124_ne_zero_of_3467` — `D = {3, 4, 6, 7}`;
* `erdos124_ne_zero_of_346` — `D = {3, 4, 6}`.

All three have `σ(D) = ∑_{d ∈ D} 1/(d − 1) > 1`, so the propagation margin of
`Erdos124.eventually_of_cap_cover` is automatic once the cap `Y` is large enough
(`margin_of_threshold` below).  What remains is the finite cap-cover certificate: the subset sums
of the labels below `Y` must contain `[E, C_k(Y) − E]`.

The certificate is produced in two steps.

1. A **seed** `labelsBelow D k Y₁` whose subset sums are certified to contain `[E, C_k(Y₁) − E]`.
   For `{3, 4, 5, 6}` the seed has four labels and is checked directly by `decide`.  For the other
   two families the seed is certified by a table of bitmask witnesses produced by a script: the
   mask selects a sublist of the seed labels and `maskSum` adds up their weights.  The table is
   split into chunks of 64 entries so that every `decide` call stays shallow.
2. The remaining labels below `Y` are absorbed by `Erdos124.interval_propagation`; the required
   margin is again a finite `decide` check.

The concrete certificates are:

| `D` | seed cap `Y₁` | seed labels | `E` | seed interval | cap `Y` |
| --- | --- | --- | --- | --- | --- |
| `{3,4,5,6}` | `9` | `3,4,5,6` | `3` | `[3, 15]` | `37` |
| `{3,4,6,7}` | `64` | `3,4,6,7,9,16,27,36,49` | `25` | `[25, 132]` | `271` |
| `{3,4,6}` | `4096` | the 16 labels `< 4096` | `987` | `[987, 5210]` | `59311` |

For `{3, 4, 6}` the label `4096` and the six labels above it (`6561, 7776, 16384, 19683, 46656,
59049`) are absorbed by propagation with `E = 987`.  In each case the propagation margin above the
cap follows from `Y (σ − 1) ≥ B + 2E − 1`; for the last two families this is an equality.

No `sorry`, `admit`, custom `axiom` or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper

open Erdos124

/-! ## Monotonicity and range-bounded description of the label rows -/

theorem labelsBelow_mono {D : Finset ℕ} {k M M' : ℕ} (h : M ≤ M') :
    labelsBelow D k M ⊆ labelsBelow D k M' := by
  intro p hp
  simp only [labelsBelow, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
  exact ⟨⟨hp.1.1, by omega⟩, hp.2.1, by omega⟩

/-- If every label of weight below `M` has exponent below `J ≤ M + 1`, then the row below `M` is
already described by the finite product `D ×ˢ Finset.range J`. -/
theorem labelsBelow_eq_of_range {D : Finset ℕ} {k M J : ℕ}
    (hJ : ∀ p, p.1 ∈ D → k ≤ p.2 → labelWeight p < M → p.2 < J) (hJM : J ≤ M + 1) :
    labelsBelow D k M =
      (D ×ˢ Finset.range J).filter (fun p ↦ k ≤ p.2 ∧ labelWeight p < M) := by
  ext p
  simp only [labelsBelow, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨h1, _⟩, h3, h4⟩
    exact ⟨⟨h1, hJ p h1 h3 h4⟩, h3, h4⟩
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    exact ⟨⟨h1, by omega⟩, h3, h4⟩

/-! ## The propagation margin from an explicit threshold -/

/-- If `σ > 1` and `Y(σ − 1) ≥ B + 2E − 1`, where `B = ∑_{d ∈ D} d^k/(d − 1)`, then the
propagation margin holds for every label of weight at least `Y`. -/
theorem margin_of_threshold {D : Finset ℕ} (hD : ∀ d ∈ D, 2 ≤ d) (k E Y : ℕ)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hY : (Y : ℚ) * (∑ d ∈ D, (d - 1 : ℚ)⁻¹ - 1) ≥
      ∑ d ∈ D, (d ^ k : ℚ) * (d - 1 : ℚ)⁻¹ + 2 * (E : ℚ) - 1) :
    ∀ M : ℕ, Y ≤ M → ∀ p ∈ labelsBelow D k (M + 1), Y ≤ labelWeight p →
      labelWeight p + 2 * E ≤
        (∑ q ∈ (labelsBelow D k (M + 1)).filter (fun q ↦ labelWeight q < labelWeight p),
          labelWeight q) + 1 := by
  intro M hM p hp hYp
  set σ := ∑ d ∈ D, (d - 1 : ℚ)⁻¹
  set B := ∑ d ∈ D, (d ^ k : ℚ) * (d - 1 : ℚ)⁻¹
  have hp' := mem_labelsBelow hp
  set w := labelWeight p
  have hw1 : 1 ≤ w := Nat.one_le_pow p.2 p.1 (by have := hD p.1 hp'.1; omega)
  have hpref : ∑ d ∈ D, powSumFrom d k w ≤
      ∑ q ∈ (labelsBelow D k (M + 1)).filter (fun q ↦ labelWeight q < w), labelWeight q :=
    prefix_ge_powSumFrom k (M + 1) w (by have := hp'.2.2; omega)
  have hcap : (w : ℚ) * σ - B ≤ ((∑ q ∈ labelsBelow D k w, labelWeight q : ℕ) : ℚ) :=
    capacity_labelsBelow hD k w hw1
  have hcap' : (w : ℚ) * σ - B ≤
      ((∑ q ∈ (labelsBelow D k (M + 1)).filter (fun q ↦ labelWeight q < w),
        labelWeight q : ℕ) : ℚ) := by
    have h1 : ((∑ d ∈ D, powSumFrom d k w : ℕ) : ℚ) ≤
        ((∑ q ∈ (labelsBelow D k (M + 1)).filter (fun q ↦ labelWeight q < w),
          labelWeight q : ℕ) : ℚ) := by exact_mod_cast hpref
    have h2 : ((∑ q ∈ labelsBelow D k w, labelWeight q : ℕ) : ℚ) =
        ((∑ d ∈ D, powSumFrom d k w : ℕ) : ℚ) := by
      congr 1
      simpa [labelWeight, powSumFrom] using (sum_labelsBelow D k w (fun d j ↦ d ^ j))
    linarith
  have hσ1 : 0 < σ - 1 := by linarith
  have hmul : (w : ℚ) * (σ - 1) ≥ B + 2 * (E : ℚ) - 1 := by
    calc (w : ℚ) * (σ - 1) ≥ (Y : ℚ) * (σ - 1) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hYp) (le_of_lt hσ1)
      _ ≥ B + 2 * (E : ℚ) - 1 := hY
  have hQ : (w : ℚ) + 2 * (E : ℚ) ≤
      ((∑ q ∈ (labelsBelow D k (M + 1)).filter (fun q ↦ labelWeight q < w),
        labelWeight q : ℕ) : ℚ) + 1 := by linarith
  exact_mod_cast hQ

/-! ## The seed reduction -/

/-- A seed certificate at cap `Y₁ ≤ Y`, together with the finite margin inside the cap `Y` and
the automatic margin above `Y`, gives eventual representability. -/
theorem eventually_of_seed {D : Finset ℕ} (hD : ∀ d ∈ D, 2 ≤ d) (hDne : D.Nonempty)
    (k E Y Y₁ : ℕ) (hY₁ : Y₁ ≤ Y)
    (hseed : ∀ n, E ≤ n → n + E ≤ ∑ q ∈ labelsBelow D k Y₁, labelWeight q →
      ∃ u ⊆ labelsBelow D k Y₁, ∑ q ∈ u, labelWeight q = n)
    (hstep : ∀ p ∈ labelsBelow D k Y \ labelsBelow D k Y₁,
      labelWeight p + 2 * E ≤
        (∑ q ∈ (labelsBelow D k Y).filter (fun q ↦ labelWeight q < labelWeight p),
          labelWeight q) + 1)
    (hσ : 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹)
    (hY : (Y : ℚ) * (∑ d ∈ D, (d - 1 : ℚ)⁻¹ - 1) ≥
      ∑ d ∈ D, (d ^ k : ℚ) * (d - 1 : ℚ)⁻¹ + 2 * (E : ℚ) - 1) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k := by
  refine eventually_of_cap_cover hD hDne k E Y ?_ (margin_of_threshold hD k E Y hσ hY)
  intro n hnE hnC
  exact interval_propagation labelWeight (labelsBelow D k Y₁) E hseed
    (labelsBelow D k Y) (labelsBelow_mono hY₁) hstep n hnE hnC

/-! ## Bitmask witnesses -/

/-- The sublist of `ls` selected by the bitmask `m`, least significant bit first. -/
def maskSel : List (ℕ × ℕ) → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | p :: ps, m => if m % 2 = 1 then p :: maskSel ps (m / 2) else maskSel ps (m / 2)

/-- The total weight of the sublist selected by the bitmask `m`. -/
def maskSum : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | p :: ps, m => (if m % 2 = 1 then labelWeight p else 0) + maskSum ps (m / 2)

/-- Lookup in a list of masks with a default value. -/
def lgetD : List ℕ → ℕ → ℕ
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => lgetD xs i

theorem maskSel_subset (ls : List (ℕ × ℕ)) (m : ℕ) : maskSel ls m ⊆ ls := by
  induction ls generalizing m with
  | nil => intro x hx; simp [maskSel] at hx
  | cons p ps ih =>
    intro x hx
    simp only [maskSel] at hx
    split_ifs at hx
    · simp at hx
      rcases hx with rfl | hx
      · simp
      · exact List.mem_cons_of_mem _ (ih (m / 2) hx)
    · exact List.mem_cons_of_mem _ (ih (m / 2) hx)

theorem maskSel_nodup {ls : List (ℕ × ℕ)} (hl : ls.Nodup) (m : ℕ) :
    (maskSel ls m).Nodup := by
  induction ls generalizing m with
  | nil => simp [maskSel]
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := List.nodup_cons.mp hl
    simp only [maskSel]
    split_ifs
    · refine List.nodup_cons.mpr ⟨?_, ih hps (m / 2)⟩
      intro hmem
      exact hp (maskSel_subset ps (m / 2) hmem)
    · exact ih hps (m / 2)

theorem maskSel_sum {ls : List (ℕ × ℕ)} (hl : ls.Nodup) (m : ℕ) :
    ∑ q ∈ (maskSel ls m).toFinset, labelWeight q = maskSum ls m := by
  induction ls generalizing m with
  | nil => simp [maskSel, maskSum]
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := List.nodup_cons.mp hl
    have hnot : p ∉ (maskSel ps (m / 2)).toFinset := by
      intro hmem
      exact hp (maskSel_subset ps (m / 2) (List.mem_toFinset.mp hmem))
    simp only [maskSel, maskSum]
    split_ifs
    · rw [List.toFinset_cons, Finset.sum_insert hnot, ih hps (m / 2)]
    · simpa using ih hps (m / 2)

/-- A table of bitmask witnesses turns into a seed cover. -/
theorem seed_of_maskTable {D : Finset ℕ} {k Y₁ E lo hi : ℕ} {ls : List (ℕ × ℕ)}
    (hnodup : ls.Nodup)
    (hls : labelsBelow D k Y₁ = ls.toFinset)
    (hC : ∑ q ∈ ls.toFinset, labelWeight q = hi + E)
    (hlo : lo = E)
    (htab : ∀ n, lo ≤ n → n ≤ hi → ∃ m, maskSum ls m = n) :
    ∀ n, E ≤ n → n + E ≤ ∑ q ∈ labelsBelow D k Y₁, labelWeight q →
      ∃ u ⊆ labelsBelow D k Y₁, ∑ q ∈ u, labelWeight q = n := by
  intro n hn1 hn2
  rw [hls] at hn2 ⊢
  rw [hC] at hn2
  obtain ⟨m, hm⟩ := htab n (by omega) (by omega)
  refine ⟨(maskSel ls m).toFinset, ?_, ?_⟩
  · intro x hx
    exact List.mem_toFinset.mpr (maskSel_subset ls m (List.mem_toFinset.mp hx))
  · rw [maskSel_sum hnodup m, hm]

/-! ## Family `{3, 4, 5, 6}` -/

/-- The family `{3, 4, 5, 6}`. -/
def D3456 : Finset ℕ := {3, 4, 5, 6}

theorem D3456_ge : ∀ d ∈ D3456, 2 ≤ d := by decide

theorem D3456_nonempty : D3456.Nonempty := by decide

theorem D3456_sigma : ∑ d ∈ D3456, (d - 1 : ℚ)⁻¹ = 77 / 60 := by
  unfold D3456
  norm_num

theorem D3456_B : ∑ d ∈ D3456, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 317 / 60 := by
  unfold D3456
  norm_num

theorem D3456_sigma_gt_one : 1 < ∑ d ∈ D3456, (d - 1 : ℚ)⁻¹ := by
  rw [D3456_sigma]; norm_num

theorem sum_labelsBelow_D3456_9 : ∑ q ∈ labelsBelow D3456 1 9, labelWeight q = 18 := by decide

theorem seed_D3456_aux : ∀ n ∈ Finset.Icc 3 15,
    ∃ u ∈ (labelsBelow D3456 1 9).powerset, ∑ q ∈ u, labelWeight q = n := by decide

theorem seed_D3456 : ∀ n, 3 ≤ n → n + 3 ≤ ∑ q ∈ labelsBelow D3456 1 9, labelWeight q →
    ∃ u ⊆ labelsBelow D3456 1 9, ∑ q ∈ u, labelWeight q = n := by
  intro n hn1 hn2
  rw [sum_labelsBelow_D3456_9] at hn2
  obtain ⟨u, hu, hsum⟩ := seed_D3456_aux n (Finset.mem_Icc.mpr ⟨hn1, by omega⟩)
  exact ⟨u, Finset.mem_powerset.mp hu, hsum⟩

theorem step_D3456 : ∀ p ∈ labelsBelow D3456 1 37 \ labelsBelow D3456 1 9,
    labelWeight p + 2 * 3 ≤
      (∑ q ∈ (labelsBelow D3456 1 37).filter (fun q ↦ labelWeight q < labelWeight p),
        labelWeight q) + 1 := by decide

theorem threshold_D3456 :
    (37 : ℚ) * (∑ d ∈ D3456, (d - 1 : ℚ)⁻¹ - 1) ≥
      ∑ d ∈ D3456, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ + 2 * (3 : ℚ) - 1 := by
  rw [D3456_sigma, D3456_B]
  norm_num

/-- **Erdős 124 for `D = {3, 4, 5, 6}` and cutoff `k = 1`.** -/
theorem erdos124_ne_zero_of_3456 :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ ({3, 4, 5, 6} : Finset ℕ), Erdos124.sumsOfDistinctPowers d 1 :=
  eventually_of_seed D3456_ge D3456_nonempty 1 3 37 9 (by decide) seed_D3456 step_D3456
    D3456_sigma_gt_one threshold_D3456

/-! ## Family `{3, 4, 6, 7}` -/

/-- The family `{3, 4, 6, 7}`. -/
def D3467 : Finset ℕ := {3, 4, 6, 7}

theorem D3467_ge : ∀ d ∈ D3467, 2 ≤ d := by decide

theorem D3467_nonempty : D3467.Nonempty := by decide

theorem D3467_sigma : ∑ d ∈ D3467, (d - 1 : ℚ)⁻¹ = 6 / 5 := by
  unfold D3467
  norm_num

theorem D3467_B : ∑ d ∈ D3467, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 26 / 5 := by
  unfold D3467
  norm_num

theorem D3467_sigma_gt_one : 1 < ∑ d ∈ D3467, (d - 1 : ℚ)⁻¹ := by
  rw [D3467_sigma]
  norm_num


/-- The seed labels below the cap `64`, in increasing weight order. -/
def fam3467Labels : List (ℕ × ℕ) :=
  [(3, 1), (4, 1), (6, 1), (7, 1), (3, 2), (4, 2),
   (3, 3), (6, 2), (7, 2)]

theorem fam3467Labels_nodup : fam3467Labels.Nodup := by decide

/-- Every label of weight `< 64` has exponent `< 4`. -/
theorem bound_fam3467_seed : ∀ p, p.1 ∈ D3467 → 1 ≤ p.2 → labelWeight p < 64 → p.2 < 4 := by
  rintro ⟨a, b⟩ h1 h2 h3
  have hD : a = 3 ∨ a = 4 ∨ a = 6 ∨ a = 7 := by simpa [D3467] using h1
  have h3' : a ^ b < 64 := h3
  rcases hD with rfl | rfl | rfl | rfl
  · by_contra h
    have hle : 3 ^ 4 ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have heq : 3 ^ 4 = 81 := by decide
    omega
  · by_contra h
    have hle : 4 ^ 4 ≤ 4 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have heq : 4 ^ 4 = 256 := by decide
    omega
  · by_contra h
    have hle : 6 ^ 4 ≤ 6 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have heq : 6 ^ 4 = 1296 := by decide
    omega
  · by_contra h
    have hle : 7 ^ 4 ≤ 7 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have heq : 7 ^ 4 = 2401 := by decide
    omega

theorem fam3467Labels_finset :
    (D3467 ×ˢ Finset.range 4).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < 64) =
      fam3467Labels.toFinset := by decide

theorem labelsBelow_D3467_64 : labelsBelow D3467 1 64 = fam3467Labels.toFinset :=
  (labelsBelow_eq_of_range bound_fam3467_seed (by decide)).trans fam3467Labels_finset

theorem fam3467_C : ∑ q ∈ fam3467Labels.toFinset, labelWeight q = 157 := by decide


/-- Witness masks, split into chunks of 64 entries so that each `decide` call stays
shallow. -/
def fam3467M0 : List ℕ :=
  [29, 30, 42, 49, 31, 43, 52, 45, 46, 53,
   54, 47, 70, 55, 59, 71, 61, 62, 77, 78,
   63, 86, 79, 145, 87, 91, 148, 93, 94, 106,
   113, 95, 107, 116, 109, 110, 117, 118, 111, 177,
   119, 123, 180, 125, 126, 181, 182, 127, 198, 183,
   187, 199, 189, 190, 205, 206, 191, 214, 207, 310,
   215, 219, 311, 221]

def fam3467M1 : List ℕ :=
  [222, 234, 241, 223, 235, 244, 237, 238, 245, 246,
   239, 404, 247, 251, 362, 253, 254, 363, 372, 255,
   366, 373, 374, 367, 433, 375, 379, 436, 381, 382,
   437, 438, 383, 454, 439, 443, 455, 445, 446, 461,
   462, 447, 470, 463]


theorem fam3467M0_ok : ∀ i ∈ Finset.range 64,
    maskSum fam3467Labels (lgetD fam3467M0 i) = i + 25 := by decide

theorem fam3467M1_ok : ∀ i ∈ Finset.range 44,
    maskSum fam3467Labels (lgetD fam3467M1 i) = i + 89 := by decide


theorem fam3467_table : ∀ n, 25 ≤ n → n ≤ 132 → ∃ m, maskSum fam3467Labels m = n := by
  intro n h1 h2
  by_cases c0 : n < 89
  · refine ⟨lgetD fam3467M0 (n - 25), ?_⟩
    have h := fam3467M0_ok (n - 25) (Finset.mem_range.mpr (by omega))
    omega
  ·
    by_cases c1 : n < 133
    · refine ⟨lgetD fam3467M1 (n - 89), ?_⟩
      have h := fam3467M1_ok (n - 89) (Finset.mem_range.mpr (by omega))
      omega
    ·
      omega

theorem seed_fam3467 : ∀ n, 25 ≤ n → n + 25 ≤ ∑ q ∈ labelsBelow D3467 1 64, labelWeight q →
    ∃ u ⊆ labelsBelow D3467 1 64, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable fam3467Labels_nodup labelsBelow_D3467_64 fam3467_C (by decide) fam3467_table


/-- The labels below the cap `271`. -/
def capfam3467Labels : List (ℕ × ℕ) :=
  [(3, 1), (4, 1), (6, 1), (7, 1), (3, 2), (4, 2),
   (3, 3), (6, 2), (7, 2), (4, 3), (3, 4), (6, 3),
   (3, 5), (4, 4)]

/-- Every label of weight `< 271` has exponent `< 6`. -/
theorem bound_fam3467_cap : ∀ p, p.1 ∈ D3467 → 1 ≤ p.2 → labelWeight p < 271 → p.2 < 6 := by
  rintro ⟨a, b⟩ h1 h2 h3
  have hD : a = 3 ∨ a = 4 ∨ a = 6 ∨ a = 7 := by simpa [D3467] using h1
  have h3' : a ^ b < 271 := h3
  rcases hD with rfl | rfl | rfl | rfl
  · by_contra h
    have hle : 3 ^ 6 ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have heq : 3 ^ 6 = 729 := by decide
    omega
  · by_contra h
    have hle : 4 ^ 6 ≤ 4 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have heq : 4 ^ 6 = 4096 := by decide
    omega
  · by_contra h
    have hle : 6 ^ 6 ≤ 6 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have heq : 6 ^ 6 = 46656 := by decide
    omega
  · by_contra h
    have hle : 7 ^ 6 ≤ 7 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have heq : 7 ^ 6 = 117649 := by decide
    omega

theorem capfam3467Labels_finset :
    (D3467 ×ˢ Finset.range 6).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < 271) =
      capfam3467Labels.toFinset := by decide

theorem labelsBelow_D3467_271 : labelsBelow D3467 1 271 = capfam3467Labels.toFinset :=
  (labelsBelow_eq_of_range bound_fam3467_cap (by decide)).trans capfam3467Labels_finset


theorem step_fam3467 : ∀ p ∈ labelsBelow D3467 1 271 \ labelsBelow D3467 1 64,
    labelWeight p + 2 * 25 ≤
      (∑ q ∈ (labelsBelow D3467 1 271).filter (fun q ↦ labelWeight q < labelWeight p),
        labelWeight q) + 1 := by
  rw [labelsBelow_D3467_271, labelsBelow_D3467_64]
  decide


theorem threshold_fam3467 :
    (271 : ℚ) * (∑ d ∈ D3467, (d - 1 : ℚ)⁻¹ - 1) ≥
      ∑ d ∈ D3467, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ + 2 * (25 : ℚ) - 1 := by
  rw [D3467_sigma, D3467_B]
  norm_num


/-- **Erdős 124 for `D = {3, 4, 6, 7}` and cutoff `k = 1`.** -/
theorem erdos124_ne_zero_of_3467 :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ ({3, 4, 6, 7} : Finset ℕ), Erdos124.sumsOfDistinctPowers d 1 :=
  eventually_of_seed D3467_ge D3467_nonempty 1 25 271 64 (by decide) seed_fam3467 step_fam3467
    D3467_sigma_gt_one threshold_fam3467

/-! ## Family `{3, 4, 6}` -/

/-- The family `{3, 4, 6}`. -/
def D346 : Finset ℕ := {3, 4, 6}

theorem D346_ge : ∀ d ∈ D346, 2 ≤ d := by decide

theorem D346_nonempty : D346.Nonempty := by decide

theorem D346_sigma : ∑ d ∈ D346, (d - 1 : ℚ)⁻¹ = 31 / 30 := by
  unfold D346
  norm_num

theorem D346_B : ∑ d ∈ D346, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 121 / 30 := by
  unfold D346
  norm_num

theorem D346_sigma_gt_one : 1 < ∑ d ∈ D346, (d - 1 : ℚ)⁻¹ := by
  rw [D346_sigma]
  norm_num


/-- The seed labels below the cap `4096`, in increasing weight order. -/
def fam346Labels : List (ℕ × ℕ) :=
  [(3, 1), (4, 1), (6, 1), (3, 2), (4, 2), (3, 3),
   (6, 2), (4, 3), (3, 4), (6, 3), (3, 5), (4, 4),
   (3, 6), (4, 5), (6, 4), (3, 7)]

theorem fam346Labels_nodup : fam346Labels.Nodup := by decide

/-- Every label of weight `< 4096` has exponent `< 8`. -/
theorem bound_fam346_seed : ∀ p, p.1 ∈ D346 → 1 ≤ p.2 → labelWeight p < 4096 → p.2 < 8 := by
  rintro ⟨a, b⟩ h1 h2 h3
  have hD : a = 3 ∨ a = 4 ∨ a = 6 := by simpa [D346] using h1
  have h3' : a ^ b < 4096 := h3
  rcases hD with rfl | rfl | rfl
  · by_contra h
    have hle : 3 ^ 8 ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have heq : 3 ^ 8 = 6561 := by decide
    omega
  · by_contra h
    have hle : 4 ^ 8 ≤ 4 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have heq : 4 ^ 8 = 65536 := by decide
    omega
  · by_contra h
    have hle : 6 ^ 8 ≤ 6 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have heq : 6 ^ 8 = 1679616 := by decide
    omega

theorem fam346Labels_finset :
    (D346 ×ˢ Finset.range 8).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < 4096) =
      fam346Labels.toFinset := by decide

theorem labelsBelow_D346_4096 : labelsBelow D346 1 4096 = fam346Labels.toFinset :=
  (labelsBelow_eq_of_range bound_fam346_seed (by decide)).trans fam346Labels_finset

theorem fam346_C : ∑ q ∈ fam346Labels.toFinset, labelWeight q = 6197 := by decide


/-- Witness masks, split into chunks of 64 entries so that each `decide` call stays
shallow. -/
def fam346M0 : List ℕ :=
  [4652, 4651, 6146, 4653, 4654, 4658, 4681, 4655, 4659, 4684,
   4661, 4662, 4685, 4665, 4663, 5153, 4668, 4667, 5156, 4669,
   4670, 4704, 4697, 4671, 4705, 4700, 4699, 4708, 4701, 4702,
   4709, 4710, 4703, 4713, 4711, 4743, 4716, 4715, 4747, 4717,
   4718, 4722, 4754, 4719, 4723, 4755, 4725, 4726, 4758, 4729,
   4727, 4759, 4732, 4731, 4763, 4733, 4734, 4766, 4773, 4735,
   4767, 4777, 4775, 5228]

def fam346M1 : List ℕ :=
  [4780, 4779, 4896, 4781, 4782, 4786, 4809, 4783, 4787, 4812,
   4789, 4790, 4813, 4793, 4791, 4903, 4796, 4795, 4907, 4797,
   4798, 4832, 4825, 4799, 4833, 4828, 4827, 4836, 4829, 4830,
   4837, 4838, 4831, 4841, 4839, 5299, 4844, 4843, 4960, 4845,
   4846, 4850, 4956, 4847, 4851, 4957, 4853, 4854, 4966, 4857,
   4855, 4967, 4860, 4859, 4971, 4861, 4862, 4974, 4978, 4863,
   4975, 4979, 5011, 4981]

def fam346M2 : List ℕ :=
  [4982, 5014, 4985, 4983, 5015, 4988, 4987, 5019, 4989, 4990,
   5022, 5029, 4991, 5023, 5033, 5031, 5371, 5036, 5035, 5374,
   5037, 5038, 5042, 5065, 5039, 5043, 5068, 5045, 5046, 5069,
   5049, 5047, 5500, 5052, 5051, 5501, 5053, 5054, 5088, 5081,
   5055, 5089, 5084, 5083, 5092, 5085, 5086, 5093, 5094, 5087,
   5097, 5095, 5555, 5100, 5099, 5558, 5101, 5102, 5106, 8435,
   5103, 5107, 6578, 5109]

def fam346M3 : List ℕ :=
  [5110, 5600, 5113, 5111, 5601, 5116, 5115, 5604, 5117, 5118,
   5605, 5606, 5119, 5609, 5607, 5636, 5612, 5611, 5637, 5613,
   5614, 5618, 5639, 5615, 5619, 5643, 5621, 5622, 5646, 5625,
   5623, 5647, 5628, 5627, 5653, 5629, 5630, 5657, 5655, 5631,
   5660, 5659, 5668, 5661, 5662, 5669, 5670, 5663, 5673, 5671,
   6681, 5676, 5675, 6684, 5677, 5678, 5682, 5705, 5679, 5683,
   5708, 5685, 5686, 5709]

def fam346M4 : List ℕ :=
  [5689, 5687, 8679, 5692, 5691, 6706, 5693, 5694, 5728, 5721,
   5695, 5729, 5724, 5723, 5732, 5725, 5726, 5733, 5734, 5727,
   5737, 5735, 5767, 5740, 5739, 5771, 5741, 5742, 5746, 5778,
   5743, 5747, 5779, 5749, 5750, 5782, 5753, 5751, 5783, 5756,
   5755, 5787, 5757, 5758, 5790, 5797, 5759, 5791, 5801, 5799,
   6775, 5804, 5803, 5920, 5805, 5806, 5810, 5833, 5807, 5811,
   5836, 5813, 5814, 5837]

def fam346M5 : List ℕ :=
  [5817, 5815, 5927, 5820, 5819, 5931, 5821, 5822, 5856, 5849,
   5823, 5857, 5852, 5851, 5860, 5853, 5854, 5861, 5862, 5855,
   5865, 5863, 6873, 5868, 5867, 5984, 5869, 5870, 5874, 5980,
   5871, 5875, 5981, 5877, 5878, 5990, 5881, 5879, 5991, 5884,
   5883, 5995, 5885, 5886, 5998, 6002, 5887, 5999, 6003, 6035,
   6005, 6006, 6038, 6009, 6007, 6039, 6012, 6011, 6043, 6013,
   6014, 6046, 6053, 6015]

def fam346M6 : List ℕ :=
  [6047, 6057, 6055, 7031, 6060, 6059, 7035, 6061, 6062, 6066,
   6089, 6063, 6067, 6092, 6069, 6070, 6093, 6073, 6071, 7422,
   6076, 6075, 7090, 6077, 6078, 6112, 6105, 6079, 6113, 6108,
   6107, 6116, 6109, 6110, 6117, 6118, 6111, 6121, 6119, 7129,
   6124, 6123, 7132, 6125, 6126, 6130, 7134, 6127, 6131, 7135,
   6133, 6134, 7603, 6137, 6135, 7606, 6140, 6139, 7154, 6141,
   6142, 7155, 9161, 6143]

def fam346M7 : List ℕ :=
  [7158, 7648, 7161, 7159, 7649, 7164, 7163, 7652, 7165, 7166,
   7653, 7654, 7167, 7657, 7655, 7684, 7660, 7659, 7685, 7661,
   7662, 7666, 7687, 7663, 7667, 7691, 7669, 7670, 7694, 7673,
   7671, 7695, 7676, 7675, 7701, 7677, 7678, 7705, 7703, 7679,
   7708, 7707, 7716, 7709, 7710, 7717, 7718, 7711, 7721, 7719,
   9702, 7724, 7723, 9703, 7725, 7726, 7730, 7753, 7727, 7731,
   7756, 7733, 7734, 7757]

def fam346M8 : List ℕ :=
  [7737, 7735, 9718, 7740, 7739, 9719, 7741, 7742, 7776, 7769,
   7743, 7777, 7772, 7771, 7780, 7773, 7774, 7781, 7782, 7775,
   7785, 7783, 7815, 7788, 7787, 7819, 7789, 7790, 7794, 7826,
   7791, 7795, 7827, 7797, 7798, 7830, 7801, 7799, 7831, 7804,
   7803, 7835, 7805, 7806, 7838, 7845, 7807, 7839, 7849, 7847,
   9825, 7852, 7851, 7968, 7853, 7854, 7858, 7881, 7855, 7859,
   7884, 7861, 7862, 7885]

def fam346M9 : List ℕ :=
  [7865, 7863, 7975, 7868, 7867, 7979, 7869, 7870, 7904, 7897,
   7871, 7905, 7900, 7899, 7908, 7901, 7902, 7909, 7910, 7903,
   7913, 7911, 9887, 7916, 7915, 8032, 7917, 7918, 7922, 8028,
   7919, 7923, 8029, 7925, 7926, 8038, 7929, 7927, 8039, 7932,
   7931, 8043, 7933, 7934, 8046, 8050, 7935, 8047, 8051, 8083,
   8053, 8054, 8086, 8057, 8055, 8087, 8060, 8059, 8091, 8061,
   8062, 8094, 8101, 8063]

def fam346M10 : List ℕ :=
  [8095, 8105, 8103, 9970, 8108, 8107, 9971, 8109, 8110, 8114,
   8137, 8111, 8115, 8140, 8117, 8118, 8141, 8121, 8119, 10094,
   8124, 8123, 10095, 8125, 8126, 8160, 8153, 8127, 8161, 8156,
   8155, 8164, 8157, 8158, 8165, 8166, 8159, 8169, 8167, 10143,
   8172, 8171, 11127, 8173, 8174, 8178, 10157, 8175, 8179, 10185,
   8181, 8182, 10188, 8185, 8183, 10189, 8188, 8187, 11518, 8189,
   8190, 11186, 10173, 8191]

def fam346M11 : List ℕ :=
  [10208, 10201, 10175, 10209, 10204, 10203, 10212, 10205, 10206, 10213,
   10214, 10207, 10217, 10215, 11225, 10220, 10219, 11228, 10221, 10222,
   10226, 11230, 10223, 10227, 11231, 10229, 10230, 11699, 10233, 10231,
   11702, 10236, 10235, 11250, 10237, 10238, 11251, 17374, 10239, 11254,
   11744, 11257, 11255, 11745, 11260, 11259, 11748, 11261, 11262, 11749,
   11750, 11263, 11753, 11751, 11780, 11756, 11755, 11781, 11757, 11758,
   11762, 11783, 11759, 11763]

def fam346M12 : List ℕ :=
  [11787, 11765, 11766, 11790, 11769, 11767, 11791, 11772, 11771, 11797,
   11773, 11774, 11801, 11799, 11775, 11804, 11803, 11812, 11805, 11806,
   11813, 11814, 11807, 11817, 11815, 12320, 11820, 11819, 12321, 11821,
   11822, 11826, 11849, 11823, 11827, 11852, 11829, 11830, 11853, 11833,
   11831, 12331, 11836, 11835, 12334, 11837, 11838, 11872, 11865, 11839,
   11873, 11868, 11867, 11876, 11869, 11870, 11877, 11878, 11871, 11881,
   11879, 11911, 11884, 11883]

def fam346M13 : List ℕ :=
  [11915, 11885, 11886, 11890, 11922, 11887, 11891, 11923, 11893, 11894,
   11926, 11897, 11895, 11927, 11900, 11899, 11931, 11901, 11902, 11934,
   11941, 11903, 11935, 11945, 11943, 12409, 11948, 11947, 12064, 11949,
   11950, 11954, 11977, 11951, 11955, 11980, 11957, 11958, 11981, 11961,
   11959, 12071, 11964, 11963, 12075, 11965, 11966, 12000, 11993, 11967,
   12001, 11996, 11995, 12004, 11997, 11998, 12005, 12006, 11999, 12009,
   12007, 12512, 12012, 12011]

def fam346M14 : List ℕ :=
  [12128, 12013, 12014, 12018, 12124, 12015, 12019, 12125, 12021, 12022,
   12134, 12025, 12023, 12135, 12028, 12027, 12139, 12029, 12030, 12142,
   12146, 12031, 12143, 12147, 12179, 12149, 12150, 12182, 12153, 12151,
   12183, 12156, 12155, 12187, 12157, 12158, 12190, 12197, 12159, 12191,
   12201, 12199, 12665, 12204, 12203, 12668, 12205, 12206, 12210, 12233,
   12207, 12211, 12236, 12213, 12214, 12237, 12217, 12215, 12715, 12220,
   12219, 12718, 12221, 12222]

def fam346M15 : List ℕ :=
  [12256, 12249, 12223, 12257, 12252, 12251, 12260, 12253, 12254, 12261,
   12262, 12255, 12265, 12263, 12768, 12268, 12267, 12769, 12269, 12270,
   12274, 12765, 12271, 12275, 12774, 12277, 12278, 12775, 12281, 12279,
   12779, 12284, 12283, 12782, 12285, 12286, 12783, 12787, 12287, 12789,
   12790, 12814, 12793, 12791, 12815, 12796, 12795, 12821, 12797, 12798,
   12825, 12823, 12799, 12828, 12827, 12836, 12829, 12830, 12837, 12838,
   12831, 12841, 12839, 19453]

def fam346M16 : List ℕ :=
  [12844, 12843, 14338, 12845, 12846, 12850, 12873, 12847, 12851, 12876,
   12853, 12854, 12877, 12857, 12855, 13345, 12860, 12859, 13348, 12861,
   12862, 12896, 12889, 12863, 12897, 12892, 12891, 12900, 12893, 12894,
   12901, 12902, 12895, 12905, 12903, 12935, 12908, 12907, 12939, 12909,
   12910, 12914, 12946, 12911, 12915, 12947, 12917, 12918, 12950, 12921,
   12919, 12951, 12924, 12923, 12955, 12925, 12926, 12958, 12965, 12927,
   12959, 12969, 12967, 13420]

def fam346M17 : List ℕ :=
  [12972, 12971, 13088, 12973, 12974, 12978, 13001, 12975, 12979, 13004,
   12981, 12982, 13005, 12985, 12983, 13095, 12988, 12987, 13099, 12989,
   12990, 13024, 13017, 12991, 13025, 13020, 13019, 13028, 13021, 13022,
   13029, 13030, 13023, 13033, 13031, 13491, 13036, 13035, 13152, 13037,
   13038, 13042, 13148, 13039, 13043, 13149, 13045, 13046, 13158, 13049,
   13047, 13159, 13052, 13051, 13163, 13053, 13054, 13166, 13170, 13055,
   13167, 13171, 13203, 13173]

def fam346M18 : List ℕ :=
  [13174, 13206, 13177, 13175, 13207, 13180, 13179, 13211, 13181, 13182,
   13214, 13221, 13183, 13215, 13225, 13223, 13563, 13228, 13227, 13566,
   13229, 13230, 13234, 13257, 13231, 13235, 13260, 13237, 13238, 13261,
   13241, 13239, 13692, 13244, 13243, 13693, 13245, 13246, 13280, 13273,
   13247, 13281, 13276, 13275, 13284, 13277, 13278, 13285, 13286, 13279,
   13289, 13287, 13747, 13292, 13291, 13750, 13293, 13294, 13298, 20396,
   13295, 13299, 14770, 13301]

def fam346M19 : List ℕ :=
  [13302, 13792, 13305, 13303, 13793, 13308, 13307, 13796, 13309, 13310,
   13797, 13798, 13311, 13801, 13799, 13828, 13804, 13803, 13829, 13805,
   13806, 13810, 13831, 13807, 13811, 13835, 13813, 13814, 13838, 13817,
   13815, 13839, 13820, 13819, 13845, 13821, 13822, 13849, 13847, 13823,
   13852, 13851, 13860, 13853, 13854, 13861, 13862, 13855, 13865, 13863,
   14873, 13868, 13867, 14876, 13869, 13870, 13874, 13897, 13871, 13875,
   13900, 13877, 13878, 13901]

def fam346M20 : List ℕ :=
  [13881, 13879, 21017, 13884, 13883, 14898, 13885, 13886, 13920, 13913,
   13887, 13921, 13916, 13915, 13924, 13917, 13918, 13925, 13926, 13919,
   13929, 13927, 13959, 13932, 13931, 13963, 13933, 13934, 13938, 13970,
   13935, 13939, 13971, 13941, 13942, 13974, 13945, 13943, 13975, 13948,
   13947, 13979, 13949, 13950, 13982, 13989, 13951, 13983, 13993, 13991,
   14967, 13996, 13995, 14112, 13997, 13998, 14002, 14025, 13999, 14003,
   14028, 14005, 14006, 14029]

def fam346M21 : List ℕ :=
  [14009, 14007, 14119, 14012, 14011, 14123, 14013, 14014, 14048, 14041,
   14015, 14049, 14044, 14043, 14052, 14045, 14046, 14053, 14054, 14047,
   14057, 14055, 15065, 14060, 14059, 14176, 14061, 14062, 14066, 14172,
   14063, 14067, 14173, 14069, 14070, 14182, 14073, 14071, 14183, 14076,
   14075, 14187, 14077, 14078, 14190, 14194, 14079, 14191, 14195, 14227,
   14197, 14198, 14230, 14201, 14199, 14231, 14204, 14203, 14235, 14205,
   14206, 14238, 14245, 14207]

def fam346M22 : List ℕ :=
  [14239, 14249, 14247, 15223, 14252, 14251, 15227, 14253, 14254, 14258,
   14281, 14255, 14259, 14284, 14261, 14262, 14285, 14265, 14263, 15614,
   14268, 14267, 15282, 14269, 14270, 14304, 14297, 14271, 14305, 14300,
   14299, 14308, 14301, 14302, 14309, 14310, 14303, 14313, 14311, 15321,
   14316, 14315, 15324, 14317, 14318, 14322, 15326, 14319, 14323, 15327,
   14325, 14326, 15795, 14329, 14327, 15798, 14332, 14331, 15346, 14333,
   14334, 15347, 21470, 14335]

def fam346M23 : List ℕ :=
  [15350, 15840, 15353, 15351, 15841, 15356, 15355, 15844, 15357, 15358,
   15845, 15846, 15359, 15849, 15847, 15876, 15852, 15851, 15877, 15853,
   15854, 15858, 15879, 15855, 15859, 15883, 15861, 15862, 15886, 15865,
   15863, 15887, 15868, 15867, 15893, 15869, 15870, 15897, 15895, 15871,
   15900, 15899, 15908, 15901, 15902, 15909, 15910, 15903, 15913, 15911,
   22037, 15916, 15915, 22041, 15917, 15918, 15922, 15945, 15919, 15923,
   15948, 15925, 15926, 15949]

def fam346M24 : List ℕ :=
  [15929, 15927, 23065, 15932, 15931, 23068, 15933, 15934, 15968, 15961,
   15935, 15969, 15964, 15963, 15972, 15965, 15966, 15973, 15974, 15967,
   15977, 15975, 16007, 15980, 15979, 16011, 15981, 15982, 15986, 16018,
   15983, 15987, 16019, 15989, 15990, 16022, 15993, 15991, 16023, 15996,
   15995, 16027, 15997, 15998, 16030, 16037, 15999, 16031, 16041, 16039,
   22134, 16044, 16043, 16160, 16045, 16046, 16050, 16073, 16047, 16051,
   16076, 16053, 16054, 16077]

def fam346M25 : List ℕ :=
  [16057, 16055, 16167, 16060, 16059, 16171, 16061, 16062, 16096, 16089,
   16063, 16097, 16092, 16091, 16100, 16093, 16094, 16101, 16102, 16095,
   16105, 16103, 22205, 16108, 16107, 16224, 16109, 16110, 16114, 16220,
   16111, 16115, 16221, 16117, 16118, 16230, 16121, 16119, 16231, 16124,
   16123, 16235, 16125, 16126, 16238, 16242, 16127, 16239, 16243, 16275,
   16245, 16246, 16278, 16249, 16247, 16279, 16252, 16251, 16283, 16253,
   16254, 16286, 16293, 16255]

def fam346M26 : List ℕ :=
  [16287, 16297, 16295, 22390, 16300, 16299, 22391, 16301, 16302, 16306,
   16329, 16303, 16307, 16332, 16309, 16310, 16333, 16313, 16311, 23415,
   16316, 16315, 23419, 16317, 16318, 16352, 16345, 16319, 16353, 16348,
   16347, 16356, 16349, 16350, 16357, 16358, 16351, 16361, 16359, 22461,
   16364, 16363, 22489, 16365, 16366, 16370, 22491, 16367, 16371, 22494,
   16373, 16374, 22495, 16377, 16375, 23513, 16380, 16379, 23516, 16381,
   16382, 22514, 23518, 16383]

def fam346M27 : List ℕ :=
  [22515, 23519, 22517, 22518, 23987, 22521, 22519, 23990, 22524, 22523,
   23538, 22525, 22526, 23539, 25545, 22527, 23542, 24032, 23545, 23543,
   24033, 23548, 23547, 24036, 23549, 23550, 24037, 24038, 23551, 24041,
   24039, 24068, 24044, 24043, 24069, 24045, 24046, 24050, 24071, 24047,
   24051, 24075, 24053, 24054, 24078, 24057, 24055, 24079, 24060, 24059,
   24085, 24061, 24062, 24089, 24087, 24063, 24092, 24091, 24100, 24093,
   24094, 24101, 24102, 24095]

def fam346M28 : List ℕ :=
  [24105, 24103, 26086, 24108, 24107, 26087, 24109, 24110, 24114, 24137,
   24111, 24115, 24140, 24117, 24118, 24141, 24121, 24119, 26102, 24124,
   24123, 26103, 24125, 24126, 24160, 24153, 24127, 24161, 24156, 24155,
   24164, 24157, 24158, 24165, 24166, 24159, 24169, 24167, 24199, 24172,
   24171, 24203, 24173, 24174, 24178, 24210, 24175, 24179, 24211, 24181,
   24182, 24214, 24185, 24183, 24215, 24188, 24187, 24219, 24189, 24190,
   24222, 24229, 24191, 24223]

def fam346M29 : List ℕ :=
  [24233, 24231, 26209, 24236, 24235, 24352, 24237, 24238, 24242, 24265,
   24239, 24243, 24268, 24245, 24246, 24269, 24249, 24247, 24359, 24252,
   24251, 24363, 24253, 24254, 24288, 24281, 24255, 24289, 24284, 24283,
   24292, 24285, 24286, 24293, 24294, 24287, 24297, 24295, 26271, 24300,
   24299, 24416, 24301, 24302, 24306, 24412, 24303, 24307, 24413, 24309,
   24310, 24422, 24313, 24311, 24423, 24316, 24315, 24427, 24317, 24318,
   24430, 24434, 24319, 24431]

def fam346M30 : List ℕ :=
  [24435, 24467, 24437, 24438, 24470, 24441, 24439, 24471, 24444, 24443,
   24475, 24445, 24446, 24478, 24485, 24447, 24479, 24489, 24487, 26354,
   24492, 24491, 26355, 24493, 24494, 24498, 24521, 24495, 24499, 24524,
   24501, 24502, 24525, 24505, 24503, 26478, 24508, 24507, 26479, 24509,
   24510, 24544, 24537, 24511, 24545, 24540, 24539, 24548, 24541, 24542,
   24549, 24550, 24543, 24553, 24551, 26527, 24556, 24555, 27511, 24557,
   24558, 24562, 26541, 24559]

def fam346M31 : List ℕ :=
  [24563, 26569, 24565, 24566, 26572, 24569, 24567, 26573, 24572, 24571,
   27902, 24573, 24574, 27570, 26557, 24575, 26592, 26585, 26559, 26593,
   26588, 26587, 26596, 26589, 26590, 26597, 26598, 26591, 26601, 26599,
   27609, 26604, 26603, 27612, 26605, 26606, 26610, 27614, 26607, 26611,
   27615, 26613, 26614, 28083, 26617, 26615, 28086, 26620, 26619, 27634,
   26621, 26622, 27635, 36540, 26623, 27638, 28128, 27641, 27639, 28129,
   27644, 27643, 28132, 27645]

def fam346M32 : List ℕ :=
  [27646, 28133, 28134, 27647, 28137, 28135, 28164, 28140, 28139, 28165,
   28141, 28142, 28146, 28167, 28143, 28147, 28171, 28149, 28150, 28174,
   28153, 28151, 28175, 28156, 28155, 28181, 28157, 28158, 28185, 28183,
   28159, 28188, 28187, 28196, 28189, 28190, 28197, 28198, 28191, 28201,
   28199, 28704, 28204, 28203, 28705, 28205, 28206, 28210, 28233, 28207,
   28211, 28236, 28213, 28214, 28237, 28217, 28215, 28715, 28220, 28219,
   28718, 28221, 28222, 28256]

def fam346M33 : List ℕ :=
  [28249, 28223, 28257, 28252, 28251, 28260, 28253, 28254, 28261, 28262,
   28255, 28265, 28263, 28295, 28268, 28267, 28299, 28269, 28270, 28274,
   28306, 28271, 28275, 28307, 28277, 28278, 28310, 28281, 28279, 28311,
   28284, 28283, 28315, 28285, 28286, 28318, 28325, 28287, 28319, 28329,
   28327, 28793, 28332, 28331, 28448, 28333, 28334, 28338, 28361, 28335,
   28339, 28364, 28341, 28342, 28365, 28345, 28343, 28455, 28348, 28347,
   28459, 28349, 28350, 28384]

def fam346M34 : List ℕ :=
  [28377, 28351, 28385, 28380, 28379, 28388, 28381, 28382, 28389, 28390,
   28383, 28393, 28391, 28896, 28396, 28395, 28512, 28397, 28398, 28402,
   28508, 28399, 28403, 28509, 28405, 28406, 28518, 28409, 28407, 28519,
   28412, 28411, 28523, 28413, 28414, 28526, 28530, 28415, 28527, 28531,
   28563, 28533, 28534, 28566, 28537, 28535, 28567, 28540, 28539, 28571,
   28541, 28542, 28574, 28581, 28543, 28575, 28585, 28583, 29049, 28588,
   28587, 29052, 28589, 28590]

def fam346M35 : List ℕ :=
  [28594, 28617, 28591, 28595, 28620, 28597, 28598, 28621, 28601, 28599,
   29099, 28604, 28603, 29102, 28605, 28606, 28640, 28633, 28607, 28641,
   28636, 28635, 28644, 28637, 28638, 28645, 28646, 28639, 28649, 28647,
   29152, 28652, 28651, 29153, 28653, 28654, 28658, 29149, 28655, 28659,
   29158, 28661, 28662, 29159, 28665, 28663, 29163, 28668, 28667, 29166,
   28669, 28670, 29167, 29171, 28671, 29173, 29174, 29198, 29177, 29175,
   29199, 29180, 29179, 29205]

def fam346M36 : List ℕ :=
  [29181, 29182, 29209, 29207, 29183, 29212, 29211, 29220, 29213, 29214,
   29221, 29222, 29215, 29225, 29223, 37783, 29228, 29227, 30722, 29229,
   29230, 29234, 29257, 29231, 29235, 29260, 29237, 29238, 29261, 29241,
   29239, 29729, 29244, 29243, 29732, 29245, 29246, 29280, 29273, 29247,
   29281, 29276, 29275, 29284, 29277, 29278, 29285, 29286, 29279, 29289,
   29287, 29319, 29292, 29291, 29323, 29293, 29294, 29298, 29330, 29295,
   29299, 29331, 29301, 29302]

def fam346M37 : List ℕ :=
  [29334, 29305, 29303, 29335, 29308, 29307, 29339, 29309, 29310, 29342,
   29349, 29311, 29343, 29353, 29351, 29804, 29356, 29355, 29472, 29357,
   29358, 29362, 29385, 29359, 29363, 29388, 29365, 29366, 29389, 29369,
   29367, 29479, 29372, 29371, 29483, 29373, 29374, 29408, 29401, 29375,
   29409, 29404, 29403, 29412, 29405, 29406, 29413, 29414, 29407, 29417,
   29415, 29875, 29420, 29419, 29536, 29421, 29422, 29426, 29532, 29423,
   29427, 29533, 29429, 29430]

def fam346M38 : List ℕ :=
  [29542, 29433, 29431, 29543, 29436, 29435, 29547, 29437, 29438, 29550,
   29554, 29439, 29551, 29555, 29587, 29557, 29558, 29590, 29561, 29559,
   29591, 29564, 29563, 29595, 29565, 29566, 29598, 29605, 29567, 29599,
   29609, 29607, 29947, 29612, 29611, 29950, 29613, 29614, 29618, 29641,
   29615, 29619, 29644, 29621, 29622, 29645, 29625, 29623, 30076, 29628,
   29627, 30077, 29629, 29630, 29664, 29657, 29631, 29665, 29660, 29659,
   29668, 29661, 29662, 29669]

def fam346M39 : List ℕ :=
  [29670, 29663, 29673, 29671, 30131, 29676, 29675, 30134, 29677, 29678,
   29682, 38585, 29679, 29683, 31154, 29685, 29686, 30176, 29689, 29687,
   30177, 29692, 29691, 30180, 29693, 29694, 30181, 30182, 29695, 30185,
   30183, 30212, 30188, 30187, 30213, 30189, 30190, 30194, 30215, 30191,
   30195, 30219, 30197, 30198, 30222, 30201, 30199, 30223, 30204, 30203,
   30229, 30205, 30206, 30233, 30231, 30207, 30236, 30235, 30244, 30237,
   30238, 30245, 30246, 30239]

def fam346M40 : List ℕ :=
  [30249, 30247, 31257, 30252, 30251, 31260, 30253, 30254, 30258, 30281,
   30255, 30259, 30284, 30261, 30262, 30285, 30265, 30263, 38829, 30268,
   30267, 31282, 30269, 30270, 30304, 30297, 30271, 30305, 30300, 30299,
   30308, 30301, 30302, 30309, 30310, 30303, 30313, 30311, 30343, 30316,
   30315, 30347, 30317, 30318, 30322, 30354, 30319, 30323, 30355, 30325,
   30326, 30358, 30329, 30327, 30359, 30332, 30331, 30363, 30333, 30334,
   30366, 30373, 30335, 30367]

def fam346M41 : List ℕ :=
  [30377, 30375, 31351, 30380, 30379, 30496, 30381, 30382, 30386, 30409,
   30383, 30387, 30412, 30389, 30390, 30413, 30393, 30391, 30503, 30396,
   30395, 30507, 30397, 30398, 30432, 30425, 30399, 30433, 30428, 30427,
   30436, 30429, 30430, 30437, 30438, 30431, 30441, 30439, 31449, 30444,
   30443, 30560, 30445, 30446, 30450, 30556, 30447, 30451, 30557, 30453,
   30454, 30566, 30457, 30455, 30567, 30460, 30459, 30571, 30461, 30462,
   30574, 30578, 30463, 30575]

def fam346M42 : List ℕ :=
  [30579, 30611, 30581, 30582, 30614, 30585, 30583, 30615, 30588, 30587,
   30619, 30589, 30590, 30622, 30629, 30591, 30623, 30633, 30631, 31607,
   30636, 30635, 31611, 30637, 30638, 30642, 30665, 30639, 30643, 30668,
   30645, 30646, 30669, 30649, 30647, 31998, 30652, 30651, 31666, 30653,
   30654, 30688, 30681, 30655, 30689, 30684, 30683, 30692, 30685, 30686,
   30693, 30694, 30687, 30697, 30695, 31705, 30700, 30699, 31708, 30701,
   30702, 30706, 31710, 30703]

def fam346M43 : List ℕ :=
  [30707, 31711, 30709, 30710, 32179, 30713, 30711, 32182, 30716, 30715,
   31730, 30717, 30718, 31731, 40636, 30719, 31734, 32224, 31737, 31735,
   32225, 31740, 31739, 32228, 31741, 31742, 32229, 32230, 31743, 32233,
   32231, 32260, 32236, 32235, 32261, 32237, 32238, 32242, 32263, 32239,
   32243, 32267, 32245, 32246, 32270, 32249, 32247, 32271, 32252, 32251,
   32277, 32253, 32254, 32281, 32279, 32255, 32284, 32283, 32292, 32285,
   32286, 32293, 32294, 32287]

def fam346M44 : List ℕ :=
  [32297, 32295, 40855, 32300, 32299, 40859, 32301, 32302, 32306, 32329,
   32303, 32307, 32332, 32309, 32310, 32333, 32313, 32311, 40877, 32316,
   32315, 40905, 32317, 32318, 32352, 32345, 32319, 32353, 32348, 32347,
   32356, 32349, 32350, 32357, 32358, 32351, 32361, 32359, 32391, 32364,
   32363, 32395, 32365, 32366, 32370, 32402, 32367, 32371, 32403, 32373,
   32374, 32406, 32377, 32375, 32407, 32380, 32379, 32411, 32381, 32382,
   32414, 32421, 32383, 32415]

def fam346M45 : List ℕ :=
  [32425, 32423, 42957, 32428, 32427, 32544, 32429, 32430, 32434, 32457,
   32431, 32435, 32460, 32437, 32438, 32461, 32441, 32439, 32551, 32444,
   32443, 32555, 32445, 32446, 32480, 32473, 32447, 32481, 32476, 32475,
   32484, 32477, 32478, 32485, 32486, 32479, 32489, 32487, 44467, 32492,
   32491, 32608, 32493, 32494, 32498, 32604, 32495, 32499, 32605, 32501,
   32502, 32614, 32505, 32503, 32615, 32508, 32507, 32619, 32509, 32510,
   32622, 32626, 32511, 32623]

def fam346M46 : List ℕ :=
  [32627, 32659, 32629, 32630, 32662, 32633, 32631, 32663, 32636, 32635,
   32667, 32637, 32638, 32670, 32677, 32639, 32671, 32681, 32679, 44539,
   32684, 32683, 44542, 32685, 32686, 32690, 32713, 32687, 32691, 32716,
   32693, 32694, 32717, 32697, 32695, 44583, 32700, 32699, 44587, 32701,
   32702, 32736, 32729, 32703, 32737, 32732, 32731, 32740, 32733, 32734,
   32741, 32742, 32735, 32745, 32743, 45102, 32748, 32747, 44640, 32749,
   32750, 32754, 44636, 32751]

def fam346M47 : List ℕ :=
  [32755, 44637, 32757, 32758, 44646, 32761, 32759, 44647, 32764, 32763,
   44651, 32765, 32766, 44654, 44658, 32767, 44655, 44659, 44691, 44661,
   44662, 44694, 44665, 44663, 44695, 44668, 44667, 44699, 44669, 44670,
   44702, 44709, 44671, 44703, 44713, 44711, 45177, 44716, 44715, 44832,
   44717, 44718, 44722, 44745, 44719, 44723, 44748, 44725, 44726, 44749,
   44729, 44727, 44839, 44732, 44731, 44843, 44733, 44734, 44768, 44761,
   44735, 44769, 44764, 44763]

def fam346M48 : List ℕ :=
  [44772, 44765, 44766, 44773, 44774, 44767, 44777, 44775, 45280, 44780,
   44779, 44896, 44781, 44782, 44786, 44892, 44783, 44787, 44893, 44789,
   44790, 44902, 44793, 44791, 44903, 44796, 44795, 44907, 44797, 44798,
   44910, 44914, 44799, 44911, 44915, 44947, 44917, 44918, 44950, 44921,
   44919, 44951, 44924, 44923, 44955, 44925, 44926, 44958, 44965, 44927,
   44959, 44969, 44967, 45433, 44972, 44971, 45436, 44973, 44974, 44978,
   45001, 44975, 44979, 45004]

def fam346M49 : List ℕ :=
  [44981, 44982, 45005, 44985, 44983, 45483, 44988, 44987, 45486, 44989,
   44990, 45024, 45017, 44991, 45025, 45020, 45019, 45028, 45021, 45022,
   45029, 45030, 45023, 45033, 45031, 45536, 45036, 45035, 45537, 45037,
   45038, 45042, 45533, 45039, 45043, 45542, 45045, 45046, 45543, 45049,
   45047, 45547, 45052, 45051, 45550, 45053, 45054, 45551, 45555, 45055,
   45557, 45558, 45582, 45561, 45559, 45583, 45564, 45563, 45589, 45565,
   45566, 45593, 45591, 45567]

def fam346M50 : List ℕ :=
  [45596, 45595, 45604, 45597, 45598, 45605, 45606, 45599, 45609, 45607,
   52221, 45612, 45611, 47106, 45613, 45614, 45618, 45641, 45615, 45619,
   45644, 45621, 45622, 45645, 45625, 45623, 46113, 45628, 45627, 46116,
   45629, 45630, 45664, 45657, 45631, 45665, 45660, 45659, 45668, 45661,
   45662, 45669, 45670, 45663, 45673, 45671, 45703, 45676, 45675, 45707,
   45677, 45678, 45682, 45714, 45679, 45683, 45715, 45685, 45686, 45718,
   45689, 45687, 45719, 45692]

def fam346M51 : List ℕ :=
  [45691, 45723, 45693, 45694, 45726, 45733, 45695, 45727, 45737, 45735,
   46188, 45740, 45739, 45856, 45741, 45742, 45746, 45769, 45743, 45747,
   45772, 45749, 45750, 45773, 45753, 45751, 45863, 45756, 45755, 45867,
   45757, 45758, 45792, 45785, 45759, 45793, 45788, 45787, 45796, 45789,
   45790, 45797, 45798, 45791, 45801, 45799, 46259, 45804, 45803, 45920,
   45805, 45806, 45810, 45916, 45807, 45811, 45917, 45813, 45814, 45926,
   45817, 45815, 45927, 45820]

def fam346M52 : List ℕ :=
  [45819, 45931, 45821, 45822, 45934, 45938, 45823, 45935, 45939, 45971,
   45941, 45942, 45974, 45945, 45943, 45975, 45948, 45947, 45979, 45949,
   45950, 45982, 45989, 45951, 45983, 45993, 45991, 46331, 45996, 45995,
   46334, 45997, 45998, 46002, 46025, 45999, 46003, 46028, 46005, 46006,
   46029, 46009, 46007, 46460, 46012, 46011, 46461, 46013, 46014, 46048,
   46041, 46015, 46049, 46044, 46043, 46052, 46045, 46046, 46053, 46054,
   46047, 46057, 46055, 46515]

def fam346M53 : List ℕ :=
  [46060, 46059, 46518, 46061, 46062, 46066, 53164, 46063, 46067, 47538,
   46069, 46070, 46560, 46073, 46071, 46561, 46076, 46075, 46564, 46077,
   46078, 46565, 46566, 46079, 46569, 46567, 46596, 46572, 46571, 46597,
   46573, 46574, 46578, 46599, 46575, 46579, 46603, 46581, 46582, 46606,
   46585, 46583, 46607, 46588, 46587, 46613, 46589, 46590, 46617, 46615,
   46591, 46620, 46619, 46628, 46621, 46622, 46629, 46630, 46623, 46633,
   46631, 47641, 46636, 46635]

def fam346M54 : List ℕ :=
  [47644, 46637, 46638, 46642, 46665, 46639, 46643, 46668, 46645, 46646,
   46669, 46649, 46647, 53785, 46652, 46651, 47666, 46653, 46654, 46688,
   46681, 46655, 46689, 46684, 46683, 46692, 46685, 46686, 46693, 46694,
   46687, 46697, 46695, 46727, 46700, 46699, 46731, 46701, 46702, 46706,
   46738, 46703, 46707, 46739, 46709, 46710, 46742, 46713, 46711, 46743,
   46716, 46715, 46747, 46717, 46718, 46750, 46757, 46719, 46751, 46761,
   46759, 47735, 46764, 46763]

def fam346M55 : List ℕ :=
  [46880, 46765, 46766, 46770, 46793, 46767, 46771, 46796, 46773, 46774,
   46797, 46777, 46775, 46887, 46780, 46779, 46891, 46781, 46782, 46816,
   46809, 46783, 46817, 46812, 46811, 46820, 46813, 46814, 46821, 46822,
   46815, 46825, 46823, 47833, 46828, 46827, 46944, 46829, 46830, 46834,
   46940, 46831, 46835, 46941, 46837, 46838, 46950, 46841, 46839, 46951,
   46844, 46843, 46955, 46845, 46846, 46958, 46962, 46847, 46959, 46963,
   46995, 46965, 46966, 46998]

def fam346M56 : List ℕ :=
  [46969, 46967, 46999, 46972, 46971, 47003, 46973, 46974, 47006, 47013,
   46975, 47007, 47017, 47015, 47991, 47020, 47019, 47995, 47021, 47022,
   47026, 47049, 47023, 47027, 47052, 47029, 47030, 47053, 47033, 47031,
   48382, 47036, 47035, 48050, 47037, 47038, 47072, 47065, 47039, 47073,
   47068, 47067, 47076, 47069, 47070, 47077, 47078, 47071, 47081, 47079,
   48089, 47084, 47083, 48092, 47085, 47086, 47090, 48094, 47087, 47091,
   48095, 47093, 47094, 48563]

def fam346M57 : List ℕ :=
  [47097, 47095, 48566, 47100, 47099, 48114, 47101, 47102, 48115, 54238,
   47103, 48118, 48608, 48121, 48119, 48609, 48124, 48123, 48612, 48125,
   48126, 48613, 48614, 48127, 48617, 48615, 48644, 48620, 48619, 48645,
   48621, 48622, 48626, 48647, 48623, 48627, 48651, 48629, 48630, 48654,
   48633, 48631, 48655, 48636, 48635, 48661, 48637, 48638, 48665, 48663,
   48639, 48668, 48667, 48676, 48669, 48670, 48677, 48678, 48671, 48681,
   48679, 54805, 48684, 48683]

def fam346M58 : List ℕ :=
  [54809, 48685, 48686, 48690, 48713, 48687, 48691, 48716, 48693, 48694,
   48717, 48697, 48695, 55833, 48700, 48699, 55836, 48701, 48702, 48736,
   48729, 48703, 48737, 48732, 48731, 48740, 48733, 48734, 48741, 48742,
   48735, 48745, 48743, 48775, 48748, 48747, 48779, 48749, 48750, 48754,
   48786, 48751, 48755, 48787, 48757, 48758, 48790, 48761, 48759, 48791,
   48764, 48763, 48795, 48765, 48766, 48798, 48805, 48767, 48799, 48809,
   48807, 54902, 48812, 48811]

def fam346M59 : List ℕ :=
  [48928, 48813, 48814, 48818, 48841, 48815, 48819, 48844, 48821, 48822,
   48845, 48825, 48823, 48935, 48828, 48827, 48939, 48829, 48830, 48864,
   48857, 48831, 48865, 48860, 48859, 48868, 48861, 48862, 48869, 48870,
   48863, 48873, 48871, 54973, 48876, 48875, 48992, 48877, 48878, 48882,
   48988, 48879, 48883, 48989, 48885, 48886, 48998, 48889, 48887, 48999,
   48892, 48891, 49003, 48893, 48894, 49006, 49010, 48895, 49007, 49011,
   49043, 49013, 49014, 49046]

def fam346M60 : List ℕ :=
  [49017, 49015, 49047, 49020, 49019, 49051, 49021, 49022, 49054, 49061,
   49023, 49055, 49065, 49063, 55158, 49068, 49067, 55159, 49069, 49070,
   49074, 49097, 49071, 49075, 49100, 49077, 49078, 49101, 49081, 49079,
   56183, 49084, 49083, 56187, 49085, 49086, 49120, 49113, 49087, 49121,
   49116, 49115, 49124, 49117, 49118, 49125, 49126, 49119, 49129, 49127,
   55229, 49132, 49131, 55257, 49133, 49134, 49138, 55259, 49135, 49139,
   55262, 49141, 49142, 55263]

def fam346M61 : List ℕ :=
  [49145, 49143, 56281, 49148, 49147, 56284, 49149, 49150, 55282, 56286,
   49151, 55283, 56287, 55285, 55286, 56755, 55289, 55287, 56758, 55292,
   55291, 56306, 55293, 55294, 56307, 58313, 55295, 56310, 56800, 56313,
   56311, 56801, 56316, 56315, 56804, 56317, 56318, 56805, 56806, 56319,
   56809, 56807, 56836, 56812, 56811, 56837, 56813, 56814, 56818, 56839,
   56815, 56819, 56843, 56821, 56822, 56846, 56825, 56823, 56847, 56828,
   56827, 56853, 56829, 56830]

def fam346M62 : List ℕ :=
  [56857, 56855, 56831, 56860, 56859, 56868, 56861, 56862, 56869, 56870,
   56863, 56873, 56871, 58854, 56876, 56875, 58855, 56877, 56878, 56882,
   56905, 56879, 56883, 56908, 56885, 56886, 56909, 56889, 56887, 58870,
   56892, 56891, 58871, 56893, 56894, 56928, 56921, 56895, 56929, 56924,
   56923, 56932, 56925, 56926, 56933, 56934, 56927, 56937, 56935, 56967,
   56940, 56939, 56971, 56941, 56942, 56946, 56978, 56943, 56947, 56979,
   56949, 56950, 56982, 56953]

def fam346M63 : List ℕ :=
  [56951, 56983, 56956, 56955, 56987, 56957, 56958, 56990, 56997, 56959,
   56991, 57001, 56999, 58977, 57004, 57003, 57120, 57005, 57006, 57010,
   57033, 57007, 57011, 57036, 57013, 57014, 57037, 57017, 57015, 57127,
   57020, 57019, 57131, 57021, 57022, 57056, 57049, 57023, 57057, 57052,
   57051, 57060, 57053, 57054, 57061, 57062, 57055, 57065, 57063, 59039,
   57068, 57067, 57184, 57069, 57070, 57074, 57180, 57071, 57075, 57181,
   57077, 57078, 57190, 57081]

def fam346M64 : List ℕ :=
  [57079, 57191, 57084, 57083, 57195, 57085, 57086, 57198, 57202, 57087,
   57199, 57203, 57235, 57205, 57206, 57238, 57209, 57207, 57239, 57212,
   57211, 57243, 57213, 57214, 57246, 57253, 57215, 57247, 57257, 57255,
   59122, 57260, 57259, 59123, 57261, 57262, 57266, 57289, 57263, 57267,
   57292, 57269, 57270, 57293, 57273, 57271, 59246, 57276, 57275, 59247,
   57277, 57278, 57312, 57305, 57279, 57313, 57308, 57307, 57316, 57309,
   57310, 57317, 57318, 57311]

def fam346M65 : List ℕ :=
  [57321, 57319, 59295, 57324, 57323, 60279, 57325, 57326, 57330, 59309,
   57327, 57331, 59337, 57333, 57334, 59340, 57337, 57335, 59341, 57340,
   57339, 60670, 57341, 57342, 60338, 59325, 57343, 59360, 59353, 59327,
   59361, 59356, 59355, 59364, 59357, 59358, 59365, 59366, 59359, 59369,
   59367, 60377, 59372, 59371, 60380, 59373, 59374, 59378, 60382, 59375,
   59379, 60383, 59381, 59382, 60851, 59385, 59383, 60854, 59388, 59387,
   60402, 59389, 59390, 60403]


theorem fam346M0_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M0 i) = i + 987 := by decide

theorem fam346M1_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M1 i) = i + 1051 := by decide

theorem fam346M2_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M2 i) = i + 1115 := by decide

theorem fam346M3_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M3 i) = i + 1179 := by decide

theorem fam346M4_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M4 i) = i + 1243 := by decide

theorem fam346M5_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M5 i) = i + 1307 := by decide

theorem fam346M6_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M6 i) = i + 1371 := by decide

theorem fam346M7_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M7 i) = i + 1435 := by decide

theorem fam346M8_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M8 i) = i + 1499 := by decide

theorem fam346M9_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M9 i) = i + 1563 := by decide

theorem fam346M10_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M10 i) = i + 1627 := by decide

theorem fam346M11_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M11 i) = i + 1691 := by decide

theorem fam346M12_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M12 i) = i + 1755 := by decide

theorem fam346M13_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M13 i) = i + 1819 := by decide

theorem fam346M14_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M14 i) = i + 1883 := by decide

theorem fam346M15_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M15 i) = i + 1947 := by decide

theorem fam346M16_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M16 i) = i + 2011 := by decide

theorem fam346M17_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M17 i) = i + 2075 := by decide

theorem fam346M18_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M18 i) = i + 2139 := by decide

theorem fam346M19_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M19 i) = i + 2203 := by decide

theorem fam346M20_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M20 i) = i + 2267 := by decide

theorem fam346M21_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M21 i) = i + 2331 := by decide

theorem fam346M22_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M22 i) = i + 2395 := by decide

theorem fam346M23_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M23 i) = i + 2459 := by decide

theorem fam346M24_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M24 i) = i + 2523 := by decide

theorem fam346M25_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M25 i) = i + 2587 := by decide

theorem fam346M26_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M26 i) = i + 2651 := by decide

theorem fam346M27_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M27 i) = i + 2715 := by decide

theorem fam346M28_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M28 i) = i + 2779 := by decide

theorem fam346M29_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M29 i) = i + 2843 := by decide

theorem fam346M30_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M30 i) = i + 2907 := by decide

theorem fam346M31_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M31 i) = i + 2971 := by decide

theorem fam346M32_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M32 i) = i + 3035 := by decide

theorem fam346M33_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M33 i) = i + 3099 := by decide

theorem fam346M34_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M34 i) = i + 3163 := by decide

theorem fam346M35_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M35 i) = i + 3227 := by decide

theorem fam346M36_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M36 i) = i + 3291 := by decide

theorem fam346M37_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M37 i) = i + 3355 := by decide

theorem fam346M38_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M38 i) = i + 3419 := by decide

theorem fam346M39_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M39 i) = i + 3483 := by decide

theorem fam346M40_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M40 i) = i + 3547 := by decide

theorem fam346M41_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M41 i) = i + 3611 := by decide

theorem fam346M42_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M42 i) = i + 3675 := by decide

theorem fam346M43_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M43 i) = i + 3739 := by decide

theorem fam346M44_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M44 i) = i + 3803 := by decide

theorem fam346M45_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M45 i) = i + 3867 := by decide

theorem fam346M46_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M46 i) = i + 3931 := by decide

theorem fam346M47_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M47 i) = i + 3995 := by decide

theorem fam346M48_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M48 i) = i + 4059 := by decide

theorem fam346M49_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M49 i) = i + 4123 := by decide

theorem fam346M50_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M50 i) = i + 4187 := by decide

theorem fam346M51_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M51 i) = i + 4251 := by decide

theorem fam346M52_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M52 i) = i + 4315 := by decide

theorem fam346M53_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M53 i) = i + 4379 := by decide

theorem fam346M54_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M54 i) = i + 4443 := by decide

theorem fam346M55_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M55 i) = i + 4507 := by decide

theorem fam346M56_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M56 i) = i + 4571 := by decide

theorem fam346M57_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M57 i) = i + 4635 := by decide

theorem fam346M58_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M58 i) = i + 4699 := by decide

theorem fam346M59_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M59 i) = i + 4763 := by decide

theorem fam346M60_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M60 i) = i + 4827 := by decide

theorem fam346M61_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M61 i) = i + 4891 := by decide

theorem fam346M62_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M62 i) = i + 4955 := by decide

theorem fam346M63_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M63 i) = i + 5019 := by decide

theorem fam346M64_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M64 i) = i + 5083 := by decide

theorem fam346M65_ok : ∀ i ∈ Finset.range 64,
    maskSum fam346Labels (lgetD fam346M65 i) = i + 5147 := by decide


theorem fam346_table : ∀ n, 987 ≤ n → n ≤ 5210 → ∃ m, maskSum fam346Labels m = n := by
  intro n h1 h2
  by_cases c0 : n < 1051
  · refine ⟨lgetD fam346M0 (n - 987), ?_⟩
    have h := fam346M0_ok (n - 987) (Finset.mem_range.mpr (by omega))
    omega
  ·
    by_cases c1 : n < 1115
    · refine ⟨lgetD fam346M1 (n - 1051), ?_⟩
      have h := fam346M1_ok (n - 1051) (Finset.mem_range.mpr (by omega))
      omega
    ·
      by_cases c2 : n < 1179
      · refine ⟨lgetD fam346M2 (n - 1115), ?_⟩
        have h := fam346M2_ok (n - 1115) (Finset.mem_range.mpr (by omega))
        omega
      ·
        by_cases c3 : n < 1243
        · refine ⟨lgetD fam346M3 (n - 1179), ?_⟩
          have h := fam346M3_ok (n - 1179) (Finset.mem_range.mpr (by omega))
          omega
        ·
          by_cases c4 : n < 1307
          · refine ⟨lgetD fam346M4 (n - 1243), ?_⟩
            have h := fam346M4_ok (n - 1243) (Finset.mem_range.mpr (by omega))
            omega
          ·
            by_cases c5 : n < 1371
            · refine ⟨lgetD fam346M5 (n - 1307), ?_⟩
              have h := fam346M5_ok (n - 1307) (Finset.mem_range.mpr (by omega))
              omega
            ·
              by_cases c6 : n < 1435
              · refine ⟨lgetD fam346M6 (n - 1371), ?_⟩
                have h := fam346M6_ok (n - 1371) (Finset.mem_range.mpr (by omega))
                omega
              ·
                by_cases c7 : n < 1499
                · refine ⟨lgetD fam346M7 (n - 1435), ?_⟩
                  have h := fam346M7_ok (n - 1435) (Finset.mem_range.mpr (by omega))
                  omega
                ·
                  by_cases c8 : n < 1563
                  · refine ⟨lgetD fam346M8 (n - 1499), ?_⟩
                    have h := fam346M8_ok (n - 1499) (Finset.mem_range.mpr (by omega))
                    omega
                  ·
                    by_cases c9 : n < 1627
                    · refine ⟨lgetD fam346M9 (n - 1563), ?_⟩
                      have h := fam346M9_ok (n - 1563) (Finset.mem_range.mpr (by omega))
                      omega
                    ·
                      by_cases c10 : n < 1691
                      · refine ⟨lgetD fam346M10 (n - 1627), ?_⟩
                        have h := fam346M10_ok (n - 1627) (Finset.mem_range.mpr (by omega))
                        omega
                      ·
                        by_cases c11 : n < 1755
                        · refine ⟨lgetD fam346M11 (n - 1691), ?_⟩
                          have h := fam346M11_ok (n - 1691) (Finset.mem_range.mpr (by omega))
                          omega
                        ·
                          by_cases c12 : n < 1819
                          · refine ⟨lgetD fam346M12 (n - 1755), ?_⟩
                            have h := fam346M12_ok (n - 1755) (Finset.mem_range.mpr (by omega))
                            omega
                          ·
                            by_cases c13 : n < 1883
                            · refine ⟨lgetD fam346M13 (n - 1819), ?_⟩
                              have h := fam346M13_ok (n - 1819) (Finset.mem_range.mpr (by omega))
                              omega
                            ·
                              by_cases c14 : n < 1947
                              · refine ⟨lgetD fam346M14 (n - 1883), ?_⟩
                                have h := fam346M14_ok (n - 1883) (Finset.mem_range.mpr (by omega))
                                omega
                              ·
                                by_cases c15 : n < 2011
                                · refine ⟨lgetD fam346M15 (n - 1947), ?_⟩
                                  have h := fam346M15_ok (n - 1947) (Finset.mem_range.mpr (by omega))
                                  omega
                                ·
                                  by_cases c16 : n < 2075
                                  · refine ⟨lgetD fam346M16 (n - 2011), ?_⟩
                                    have h := fam346M16_ok (n - 2011) (Finset.mem_range.mpr (by omega))
                                    omega
                                  ·
                                    by_cases c17 : n < 2139
                                    · refine ⟨lgetD fam346M17 (n - 2075), ?_⟩
                                      have h := fam346M17_ok (n - 2075) (Finset.mem_range.mpr (by omega))
                                      omega
                                    ·
                                      by_cases c18 : n < 2203
                                      · refine ⟨lgetD fam346M18 (n - 2139), ?_⟩
                                        have h := fam346M18_ok (n - 2139) (Finset.mem_range.mpr (by omega))
                                        omega
                                      ·
                                        by_cases c19 : n < 2267
                                        · refine ⟨lgetD fam346M19 (n - 2203), ?_⟩
                                          have h := fam346M19_ok (n - 2203) (Finset.mem_range.mpr (by omega))
                                          omega
                                        ·
                                          by_cases c20 : n < 2331
                                          · refine ⟨lgetD fam346M20 (n - 2267), ?_⟩
                                            have h := fam346M20_ok (n - 2267) (Finset.mem_range.mpr (by omega))
                                            omega
                                          ·
                                            by_cases c21 : n < 2395
                                            · refine ⟨lgetD fam346M21 (n - 2331), ?_⟩
                                              have h := fam346M21_ok (n - 2331) (Finset.mem_range.mpr (by omega))
                                              omega
                                            ·
                                              by_cases c22 : n < 2459
                                              · refine ⟨lgetD fam346M22 (n - 2395), ?_⟩
                                                have h := fam346M22_ok (n - 2395) (Finset.mem_range.mpr (by omega))
                                                omega
                                              ·
                                                by_cases c23 : n < 2523
                                                · refine ⟨lgetD fam346M23 (n - 2459), ?_⟩
                                                  have h := fam346M23_ok (n - 2459) (Finset.mem_range.mpr (by omega))
                                                  omega
                                                ·
                                                  by_cases c24 : n < 2587
                                                  · refine ⟨lgetD fam346M24 (n - 2523), ?_⟩
                                                    have h := fam346M24_ok (n - 2523) (Finset.mem_range.mpr (by omega))
                                                    omega
                                                  ·
                                                    by_cases c25 : n < 2651
                                                    · refine ⟨lgetD fam346M25 (n - 2587), ?_⟩
                                                      have h := fam346M25_ok (n - 2587) (Finset.mem_range.mpr (by omega))
                                                      omega
                                                    ·
                                                      by_cases c26 : n < 2715
                                                      · refine ⟨lgetD fam346M26 (n - 2651), ?_⟩
                                                        have h := fam346M26_ok (n - 2651) (Finset.mem_range.mpr (by omega))
                                                        omega
                                                      ·
                                                        by_cases c27 : n < 2779
                                                        · refine ⟨lgetD fam346M27 (n - 2715), ?_⟩
                                                          have h := fam346M27_ok (n - 2715) (Finset.mem_range.mpr (by omega))
                                                          omega
                                                        ·
                                                          by_cases c28 : n < 2843
                                                          · refine ⟨lgetD fam346M28 (n - 2779), ?_⟩
                                                            have h := fam346M28_ok (n - 2779) (Finset.mem_range.mpr (by omega))
                                                            omega
                                                          ·
                                                            by_cases c29 : n < 2907
                                                            · refine ⟨lgetD fam346M29 (n - 2843), ?_⟩
                                                              have h := fam346M29_ok (n - 2843) (Finset.mem_range.mpr (by omega))
                                                              omega
                                                            ·
                                                              by_cases c30 : n < 2971
                                                              · refine ⟨lgetD fam346M30 (n - 2907), ?_⟩
                                                                have h := fam346M30_ok (n - 2907) (Finset.mem_range.mpr (by omega))
                                                                omega
                                                              ·
                                                                by_cases c31 : n < 3035
                                                                · refine ⟨lgetD fam346M31 (n - 2971), ?_⟩
                                                                  have h := fam346M31_ok (n - 2971) (Finset.mem_range.mpr (by omega))
                                                                  omega
                                                                ·
                                                                  by_cases c32 : n < 3099
                                                                  · refine ⟨lgetD fam346M32 (n - 3035), ?_⟩
                                                                    have h := fam346M32_ok (n - 3035) (Finset.mem_range.mpr (by omega))
                                                                    omega
                                                                  ·
                                                                    by_cases c33 : n < 3163
                                                                    · refine ⟨lgetD fam346M33 (n - 3099), ?_⟩
                                                                      have h := fam346M33_ok (n - 3099) (Finset.mem_range.mpr (by omega))
                                                                      omega
                                                                    ·
                                                                      by_cases c34 : n < 3227
                                                                      · refine ⟨lgetD fam346M34 (n - 3163), ?_⟩
                                                                        have h := fam346M34_ok (n - 3163) (Finset.mem_range.mpr (by omega))
                                                                        omega
                                                                      ·
                                                                        by_cases c35 : n < 3291
                                                                        · refine ⟨lgetD fam346M35 (n - 3227), ?_⟩
                                                                          have h := fam346M35_ok (n - 3227) (Finset.mem_range.mpr (by omega))
                                                                          omega
                                                                        ·
                                                                          by_cases c36 : n < 3355
                                                                          · refine ⟨lgetD fam346M36 (n - 3291), ?_⟩
                                                                            have h := fam346M36_ok (n - 3291) (Finset.mem_range.mpr (by omega))
                                                                            omega
                                                                          ·
                                                                            by_cases c37 : n < 3419
                                                                            · refine ⟨lgetD fam346M37 (n - 3355), ?_⟩
                                                                              have h := fam346M37_ok (n - 3355) (Finset.mem_range.mpr (by omega))
                                                                              omega
                                                                            ·
                                                                              by_cases c38 : n < 3483
                                                                              · refine ⟨lgetD fam346M38 (n - 3419), ?_⟩
                                                                                have h := fam346M38_ok (n - 3419) (Finset.mem_range.mpr (by omega))
                                                                                omega
                                                                              ·
                                                                                by_cases c39 : n < 3547
                                                                                · refine ⟨lgetD fam346M39 (n - 3483), ?_⟩
                                                                                  have h := fam346M39_ok (n - 3483) (Finset.mem_range.mpr (by omega))
                                                                                  omega
                                                                                ·
                                                                                  by_cases c40 : n < 3611
                                                                                  · refine ⟨lgetD fam346M40 (n - 3547), ?_⟩
                                                                                    have h := fam346M40_ok (n - 3547) (Finset.mem_range.mpr (by omega))
                                                                                    omega
                                                                                  ·
                                                                                    by_cases c41 : n < 3675
                                                                                    · refine ⟨lgetD fam346M41 (n - 3611), ?_⟩
                                                                                      have h := fam346M41_ok (n - 3611) (Finset.mem_range.mpr (by omega))
                                                                                      omega
                                                                                    ·
                                                                                      by_cases c42 : n < 3739
                                                                                      · refine ⟨lgetD fam346M42 (n - 3675), ?_⟩
                                                                                        have h := fam346M42_ok (n - 3675) (Finset.mem_range.mpr (by omega))
                                                                                        omega
                                                                                      ·
                                                                                        by_cases c43 : n < 3803
                                                                                        · refine ⟨lgetD fam346M43 (n - 3739), ?_⟩
                                                                                          have h := fam346M43_ok (n - 3739) (Finset.mem_range.mpr (by omega))
                                                                                          omega
                                                                                        ·
                                                                                          by_cases c44 : n < 3867
                                                                                          · refine ⟨lgetD fam346M44 (n - 3803), ?_⟩
                                                                                            have h := fam346M44_ok (n - 3803) (Finset.mem_range.mpr (by omega))
                                                                                            omega
                                                                                          ·
                                                                                            by_cases c45 : n < 3931
                                                                                            · refine ⟨lgetD fam346M45 (n - 3867), ?_⟩
                                                                                              have h := fam346M45_ok (n - 3867) (Finset.mem_range.mpr (by omega))
                                                                                              omega
                                                                                            ·
                                                                                              by_cases c46 : n < 3995
                                                                                              · refine ⟨lgetD fam346M46 (n - 3931), ?_⟩
                                                                                                have h := fam346M46_ok (n - 3931) (Finset.mem_range.mpr (by omega))
                                                                                                omega
                                                                                              ·
                                                                                                by_cases c47 : n < 4059
                                                                                                · refine ⟨lgetD fam346M47 (n - 3995), ?_⟩
                                                                                                  have h := fam346M47_ok (n - 3995) (Finset.mem_range.mpr (by omega))
                                                                                                  omega
                                                                                                ·
                                                                                                  by_cases c48 : n < 4123
                                                                                                  · refine ⟨lgetD fam346M48 (n - 4059), ?_⟩
                                                                                                    have h := fam346M48_ok (n - 4059) (Finset.mem_range.mpr (by omega))
                                                                                                    omega
                                                                                                  ·
                                                                                                    by_cases c49 : n < 4187
                                                                                                    · refine ⟨lgetD fam346M49 (n - 4123), ?_⟩
                                                                                                      have h := fam346M49_ok (n - 4123) (Finset.mem_range.mpr (by omega))
                                                                                                      omega
                                                                                                    ·
                                                                                                      by_cases c50 : n < 4251
                                                                                                      · refine ⟨lgetD fam346M50 (n - 4187), ?_⟩
                                                                                                        have h := fam346M50_ok (n - 4187) (Finset.mem_range.mpr (by omega))
                                                                                                        omega
                                                                                                      ·
                                                                                                        by_cases c51 : n < 4315
                                                                                                        · refine ⟨lgetD fam346M51 (n - 4251), ?_⟩
                                                                                                          have h := fam346M51_ok (n - 4251) (Finset.mem_range.mpr (by omega))
                                                                                                          omega
                                                                                                        ·
                                                                                                          by_cases c52 : n < 4379
                                                                                                          · refine ⟨lgetD fam346M52 (n - 4315), ?_⟩
                                                                                                            have h := fam346M52_ok (n - 4315) (Finset.mem_range.mpr (by omega))
                                                                                                            omega
                                                                                                          ·
                                                                                                            by_cases c53 : n < 4443
                                                                                                            · refine ⟨lgetD fam346M53 (n - 4379), ?_⟩
                                                                                                              have h := fam346M53_ok (n - 4379) (Finset.mem_range.mpr (by omega))
                                                                                                              omega
                                                                                                            ·
                                                                                                              by_cases c54 : n < 4507
                                                                                                              · refine ⟨lgetD fam346M54 (n - 4443), ?_⟩
                                                                                                                have h := fam346M54_ok (n - 4443) (Finset.mem_range.mpr (by omega))
                                                                                                                omega
                                                                                                              ·
                                                                                                                by_cases c55 : n < 4571
                                                                                                                · refine ⟨lgetD fam346M55 (n - 4507), ?_⟩
                                                                                                                  have h := fam346M55_ok (n - 4507) (Finset.mem_range.mpr (by omega))
                                                                                                                  omega
                                                                                                                ·
                                                                                                                  by_cases c56 : n < 4635
                                                                                                                  · refine ⟨lgetD fam346M56 (n - 4571), ?_⟩
                                                                                                                    have h := fam346M56_ok (n - 4571) (Finset.mem_range.mpr (by omega))
                                                                                                                    omega
                                                                                                                  ·
                                                                                                                    by_cases c57 : n < 4699
                                                                                                                    · refine ⟨lgetD fam346M57 (n - 4635), ?_⟩
                                                                                                                      have h := fam346M57_ok (n - 4635) (Finset.mem_range.mpr (by omega))
                                                                                                                      omega
                                                                                                                    ·
                                                                                                                      by_cases c58 : n < 4763
                                                                                                                      · refine ⟨lgetD fam346M58 (n - 4699), ?_⟩
                                                                                                                        have h := fam346M58_ok (n - 4699) (Finset.mem_range.mpr (by omega))
                                                                                                                        omega
                                                                                                                      ·
                                                                                                                        by_cases c59 : n < 4827
                                                                                                                        · refine ⟨lgetD fam346M59 (n - 4763), ?_⟩
                                                                                                                          have h := fam346M59_ok (n - 4763) (Finset.mem_range.mpr (by omega))
                                                                                                                          omega
                                                                                                                        ·
                                                                                                                          by_cases c60 : n < 4891
                                                                                                                          · refine ⟨lgetD fam346M60 (n - 4827), ?_⟩
                                                                                                                            have h := fam346M60_ok (n - 4827) (Finset.mem_range.mpr (by omega))
                                                                                                                            omega
                                                                                                                          ·
                                                                                                                            by_cases c61 : n < 4955
                                                                                                                            · refine ⟨lgetD fam346M61 (n - 4891), ?_⟩
                                                                                                                              have h := fam346M61_ok (n - 4891) (Finset.mem_range.mpr (by omega))
                                                                                                                              omega
                                                                                                                            ·
                                                                                                                              by_cases c62 : n < 5019
                                                                                                                              · refine ⟨lgetD fam346M62 (n - 4955), ?_⟩
                                                                                                                                have h := fam346M62_ok (n - 4955) (Finset.mem_range.mpr (by omega))
                                                                                                                                omega
                                                                                                                              ·
                                                                                                                                by_cases c63 : n < 5083
                                                                                                                                · refine ⟨lgetD fam346M63 (n - 5019), ?_⟩
                                                                                                                                  have h := fam346M63_ok (n - 5019) (Finset.mem_range.mpr (by omega))
                                                                                                                                  omega
                                                                                                                                ·
                                                                                                                                  by_cases c64 : n < 5147
                                                                                                                                  · refine ⟨lgetD fam346M64 (n - 5083), ?_⟩
                                                                                                                                    have h := fam346M64_ok (n - 5083) (Finset.mem_range.mpr (by omega))
                                                                                                                                    omega
                                                                                                                                  ·
                                                                                                                                    by_cases c65 : n < 5211
                                                                                                                                    · refine ⟨lgetD fam346M65 (n - 5147), ?_⟩
                                                                                                                                      have h := fam346M65_ok (n - 5147) (Finset.mem_range.mpr (by omega))
                                                                                                                                      omega
                                                                                                                                    ·
                                                                                                                                      omega

theorem seed_fam346 : ∀ n, 987 ≤ n → n + 987 ≤ ∑ q ∈ labelsBelow D346 1 4096, labelWeight q →
    ∃ u ⊆ labelsBelow D346 1 4096, ∑ q ∈ u, labelWeight q = n :=
  seed_of_maskTable fam346Labels_nodup labelsBelow_D346_4096 fam346_C (by decide) fam346_table


/-- The labels below the cap `59311`. -/
def capfam346Labels : List (ℕ × ℕ) :=
  [(3, 1), (4, 1), (6, 1), (3, 2), (4, 2), (3, 3),
   (6, 2), (4, 3), (3, 4), (6, 3), (3, 5), (4, 4),
   (3, 6), (4, 5), (6, 4), (3, 7), (4, 6), (3, 8),
   (6, 5), (4, 7), (3, 9), (6, 6), (3, 10)]

/-- Every label of weight `< 59311` has exponent `< 11`. -/
theorem bound_fam346_cap : ∀ p, p.1 ∈ D346 → 1 ≤ p.2 → labelWeight p < 59311 → p.2 < 11 := by
  rintro ⟨a, b⟩ h1 h2 h3
  have hD : a = 3 ∨ a = 4 ∨ a = 6 := by simpa [D346] using h1
  have h3' : a ^ b < 59311 := h3
  rcases hD with rfl | rfl | rfl
  · by_contra h
    have hle : 3 ^ 11 ≤ 3 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have heq : 3 ^ 11 = 177147 := by decide
    omega
  · by_contra h
    have hle : 4 ^ 11 ≤ 4 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have heq : 4 ^ 11 = 4194304 := by decide
    omega
  · by_contra h
    have hle : 6 ^ 11 ≤ 6 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    have heq : 6 ^ 11 = 362797056 := by decide
    omega

theorem capfam346Labels_finset :
    (D346 ×ˢ Finset.range 11).filter (fun p ↦ 1 ≤ p.2 ∧ labelWeight p < 59311) =
      capfam346Labels.toFinset := by decide

theorem labelsBelow_D346_59311 : labelsBelow D346 1 59311 = capfam346Labels.toFinset :=
  (labelsBelow_eq_of_range bound_fam346_cap (by decide)).trans capfam346Labels_finset


theorem step_fam346 : ∀ p ∈ labelsBelow D346 1 59311 \ labelsBelow D346 1 4096,
    labelWeight p + 2 * 987 ≤
      (∑ q ∈ (labelsBelow D346 1 59311).filter (fun q ↦ labelWeight q < labelWeight p),
        labelWeight q) + 1 := by
  rw [labelsBelow_D346_59311, labelsBelow_D346_4096]
  decide


theorem threshold_fam346 :
    (59311 : ℚ) * (∑ d ∈ D346, (d - 1 : ℚ)⁻¹ - 1) ≥
      ∑ d ∈ D346, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ + 2 * (987 : ℚ) - 1 := by
  rw [D346_sigma, D346_B]
  norm_num


/-- **Erdős 124 for `D = {3, 4, 6}` and cutoff `k = 1`.** -/
theorem erdos124_ne_zero_of_346 :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ ({3, 4, 6} : Finset ℕ), Erdos124.sumsOfDistinctPowers d 1 :=
  eventually_of_seed D346_ge D346_nonempty 1 987 59311 4096 (by decide) seed_fam346 step_fam346
    D346_sigma_gt_one threshold_fam346


end Erdos124.Paper
