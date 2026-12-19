import Erdos124.Defs
import Erdos124.Propagation

open Filter
open scoped Pointwise

namespace Erdos124.Paper.Criterion

/-!
# A seed-plus-margin criterion for whole classes of tuples

`Erdos124.eventually_of_cap_cover` reduces the positive-cutoff statement for a tuple `D` to two
facts at a single cap `Y`:

* the **cap cover**: the subset sums of `labelsBelow D k Y` contain `[E, C_k(Y) − E]`;
* the **margin**: every label of weight `w ≥ Y` satisfies `w + 2E ≤ (capacity below `w`) + 1`.

Both facts are *monotone in the tuple*: if they hold for a subtuple `D₀ ⊆ D`, then they hold for
`D`.  This file packages that observation, so that a single verified seed for a small tuple `D₀`
yields the positive-cutoff statement for **every** tuple containing `D₀` — an infinite class of
tuples at once.

The ingredients are:

* `cover_insert` / `cover_of_extra`: the sumset step (adding a label of weight `w` to a set whose
  subset sums contain `[a, T]` extends the interval to `[a, T + w]` as soon as `w + a ≤ T + 1`);
* `cap_cover_of_seed`: a seed interval for `labelsBelow D₀ k Y` plus the bound
  `w + E ≤ C₀ − E + 1` for the extra labels of `D` below `Y` gives the cap cover for `D`;
* `margin_of_subset`: the margin for `D` follows from the capacity of `D₀`;
* `margin_of_capacity`: for `σ(D₀) > 1` the margin of `D₀` holds for all `w ≥ W₀`;
* `margin_of_jumps` / `margin_of_jump_list`: the remaining range `[Y, W₀)` only has to be checked
  at the label weights of `D₀` (the capacity is a step function);
* `eventually_of_seed_family` / `eventually_of_seed_family_capacity`: the packaged theorems.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

/-! ### The sumset step -/

/-- **Sumset step.**  If the subset sums of `s` contain `[a, T]` and `p ∉ s` has weight
`w p + a ≤ T + 1`, then the subset sums of `insert p s` contain `[a, T + w p]`. -/
theorem cover_insert {ι : Type*} [DecidableEq ι] (w : ι → ℕ) (s : Finset ι) (a T : ℕ)
    (hcover : ∀ n, a ≤ n → n ≤ T → ∃ u ⊆ s, ∑ q ∈ u, w q = n)
    {p : ι} (hp : p ∉ s) (hw : w p + a ≤ T + 1) :
    ∀ n, a ≤ n → n ≤ T + w p → ∃ u ⊆ insert p s, ∑ q ∈ u, w q = n := by
  intro n hn1 hn2
  by_cases hnT : n ≤ T
  · obtain ⟨u, hus, hu⟩ := hcover n hn1 hnT
    exact ⟨u, hus.trans (Finset.subset_insert p s), hu⟩
  · obtain ⟨u, hus, hu⟩ := hcover (n - w p) (by omega) (by omega)
    refine ⟨insert p u, Finset.insert_subset_insert p hus, ?_⟩
    rw [Finset.sum_insert (fun h ↦ hp (hus h)), hu]
    omega

/-- **Iterated sumset step.**  If the subset sums of `s` contain `[a, T]`, then the subset sums of
any `t ⊇ s` contain `[a, T + ∑_{t \ s} w]`, provided every extra label satisfies
`w p + a ≤ T + 1` (the bound is stated for the initial interval, so it only gets easier). -/
theorem cover_of_extra {ι : Type*} [DecidableEq ι] (w : ι → ℕ) (s : Finset ι) (a T : ℕ)
    (hcover : ∀ n, a ≤ n → n ≤ T → ∃ u ⊆ s, ∑ q ∈ u, w q = n) :
    ∀ t : Finset ι, s ⊆ t → (∀ p ∈ t \ s, w p + a ≤ T + 1) →
      ∀ n, a ≤ n → n ≤ T + ∑ p ∈ t \ s, w p → ∃ u ⊆ t, ∑ q ∈ u, w q = n := by
  intro t
  refine Finset.strongInductionOn
    (p := fun t ↦ s ⊆ t → (∀ p ∈ t \ s, w p + a ≤ T + 1) →
      ∀ n, a ≤ n → n ≤ T + ∑ p ∈ t \ s, w p → ∃ u ⊆ t, ∑ q ∈ u, w q = n) t ?_
  intro t ih hst hgap n hn1 hn2
  by_cases hts : t \ s = ∅
  · have hteq : t = s := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hts) hst
    subst hteq
    simp only [Finset.sdiff_self, Finset.sum_empty, add_zero] at hn2
    obtain ⟨u, hus, hu⟩ := hcover n hn1 hn2
    exact ⟨u, hus, hu⟩
  · obtain ⟨p, hp⟩ := Finset.ne_empty_iff_nonempty.mp hts
    have hpT : p ∈ t := (Finset.mem_sdiff.mp hp).1
    have hps : p ∉ s := (Finset.mem_sdiff.mp hp).2
    set t' := t.erase p
    have ht'sub : t' ⊂ t := Finset.erase_ssubset hpT
    have hst' : s ⊆ t' := fun q hq ↦ Finset.mem_erase.mpr ⟨fun h ↦ hps (h ▸ hq), hst hq⟩
    have hgap' : ∀ q ∈ t' \ s, w q + a ≤ T + 1 := fun q hq ↦
      hgap q (Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hq).1,
        (Finset.mem_sdiff.mp hq).2⟩)
    have hsum : ∑ q ∈ t \ s, w q = ∑ q ∈ t' \ s, w q + w p := by
      have hsdiff : t \ s = insert p (t' \ s) := by
        ext q
        simp only [Finset.mem_sdiff, Finset.mem_insert, t', Finset.mem_erase]
        constructor
        · rintro ⟨hqT, hqS⟩
          by_cases hqp : q = p
          · exact Or.inl hqp
          · exact Or.inr ⟨⟨hqp, hqT⟩, hqS⟩
        · rintro (rfl | ⟨⟨_, hqT⟩, hqS⟩)
          · exact ⟨hpT, hps⟩
          · exact ⟨hqT, hqS⟩
      have hpnot : p ∉ t' \ s := by simp [t', Finset.mem_sdiff, Finset.mem_erase]
      rw [hsdiff, Finset.sum_insert hpnot]
      exact add_comm _ _
    have hcov : ∀ m, a ≤ m → m ≤ T + ∑ q ∈ t' \ s, w q → ∃ u ⊆ t', ∑ q ∈ u, w q = m :=
      ih t' ht'sub hst' hgap'
    have hwp : w p + a ≤ (T + ∑ q ∈ t' \ s, w q) + 1 := by
      have := hgap p hp
      omega
    have hins := cover_insert w t' a (T + ∑ q ∈ t' \ s, w q) hcov
      (Finset.notMem_erase p t) hwp
    have hn2' : n ≤ (T + ∑ q ∈ t' \ s, w q) + w p := by omega
    obtain ⟨u, hut, hu⟩ := hins n hn1 hn2'
    rw [Finset.insert_erase hpT] at hut
    exact ⟨u, hut, hu⟩

/-- A bounded witness version of the cap cover: it is enough to exhibit, for every `n` in
`[E, C − E]`, a subset of `L` with sum `n`. -/
theorem cover_of_powerset_witness {ι : Type*} [DecidableEq ι] (w : ι → ℕ) (L : Finset ι) (E : ℕ)
    (hwit : ∀ n ∈ Finset.Icc E (∑ q ∈ L, w q - E), ∃ u ∈ L.powerset, ∑ q ∈ u, w q = n) :
    ∀ n, E ≤ n → n + E ≤ ∑ q ∈ L, w q → ∃ u ⊆ L, ∑ q ∈ u, w q = n := by
  intro n hn1 hn2
  have hmem : n ∈ Finset.Icc E (∑ q ∈ L, w q - E) := Finset.mem_Icc.mpr ⟨hn1, by omega⟩
  obtain ⟨u, hu, hsum⟩ := hwit n hmem
  exact ⟨u, Finset.mem_powerset.mp hu, hsum⟩

/-! ### Monotonicity of the label sets -/

theorem labelsBelow_mono_D {D₀ D : Finset ℕ} (hsub : D₀ ⊆ D) (k M : ℕ) :
    labelsBelow D₀ k M ⊆ labelsBelow D k M := by
  intro p hp
  unfold labelsBelow at hp ⊢
  simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
  exact ⟨⟨hsub hp.1.1, hp.1.2⟩, hp.2.1, hp.2.2⟩

theorem labelsBelow_mono_of_lt {D : Finset ℕ} {k M w : ℕ} {q : ℕ × ℕ}
    (hq : q ∈ labelsBelow D k M) (hw : labelWeight q < w) (hM : M ≤ w) :
    q ∈ labelsBelow D k w := by
  unfold labelsBelow at hq ⊢
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq ⊢
  exact ⟨⟨hq.1.1, by omega⟩, hq.2.1, hw⟩

/-- Downward version: a label of weight `< w` lies below the cap `w`, whatever the cap it was
found below. -/
theorem labelsBelow_of_lt {D : Finset ℕ} {k M w : ℕ} {q : ℕ × ℕ} (hD : ∀ d ∈ D, 2 ≤ d)
    (hq : q ∈ labelsBelow D k M) (hw : labelWeight q < w) :
    q ∈ labelsBelow D k w := by
  have hq' := mem_labelsBelow hq
  rw [labelsBelow, Finset.mem_filter, Finset.mem_product]
  refine ⟨⟨hq'.1, Finset.mem_range.mpr ?_⟩, hq'.2.1, hw⟩
  have hlt : q.2 < q.1 ^ q.2 := Nat.lt_pow_self (by have := hD q.1 hq'.1; omega)
  have hw' : q.1 ^ q.2 < w := hw
  omega

/-- A concrete description of `labelsBelow D k Y` by a finset `L`. -/
theorem labelsBelow_eq {D : Finset ℕ} {k Y : ℕ} {L : Finset (ℕ × ℕ)} (hD : ∀ d ∈ D, 2 ≤ d)
    (h1 : ∀ p ∈ L, p.1 ∈ D ∧ k ≤ p.2 ∧ labelWeight p < Y)
    (h2 : ∀ p : ℕ × ℕ, p.1 ∈ D → k ≤ p.2 → labelWeight p < Y → p ∈ L) :
    labelsBelow D k Y = L := by
  ext p
  constructor
  · intro hp
    have hp' := mem_labelsBelow hp
    exact h2 p hp'.1 hp'.2.1 hp'.2.2
  · intro hp
    obtain ⟨h1', h2', h3'⟩ := h1 p hp
    rw [labelsBelow, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨h1', ?_⟩, h2', h3'⟩
    rw [Finset.mem_range]
    have hlt : p.2 < p.1 ^ p.2 := Nat.lt_pow_self (by have := hD p.1 h1'; omega)
    have hlt' : p.2 < Y := lt_of_lt_of_le hlt (le_of_lt h3')
    omega

/-! ### The cap cover for a superset -/

/-- **Cap cover for a superset.**  If the subset sums of `labelsBelow D₀ k Y` contain
`[E, C₀ − E]` and every extra label of `D` below `Y` has weight `w` with `w + E ≤ C₀ − E + 1`,
then the subset sums of `labelsBelow D k Y` contain `[E, C_k(Y) − E]`. -/
theorem cap_cover_of_seed {D₀ D : Finset ℕ} (k Y E : ℕ) (hsub : D₀ ⊆ D)
    (hseed : ∀ n, E ≤ n → n + E ≤ ∑ q ∈ labelsBelow D₀ k Y, labelWeight q →
      ∃ u ⊆ labelsBelow D₀ k Y, ∑ q ∈ u, labelWeight q = n)
    (hgap : ∀ p ∈ labelsBelow D k Y \ labelsBelow D₀ k Y,
      labelWeight p + E ≤ (∑ q ∈ labelsBelow D₀ k Y, labelWeight q) - E + 1) :
    ∀ n, E ≤ n → n + E ≤ ∑ q ∈ labelsBelow D k Y, labelWeight q →
      ∃ u ⊆ labelsBelow D k Y, ∑ q ∈ u, labelWeight q = n := by
  set s := labelsBelow D₀ k Y
  set t := labelsBelow D k Y
  have hst : s ⊆ t := labelsBelow_mono_D hsub k Y
  have hcover : ∀ n, E ≤ n → n ≤ (∑ q ∈ s, labelWeight q) - E →
      ∃ u ⊆ s, ∑ q ∈ u, labelWeight q = n := fun n hn1 hn2 ↦ hseed n hn1 (by omega)
  have hmain := cover_of_extra labelWeight s E ((∑ q ∈ s, labelWeight q) - E) hcover t hst hgap
  intro n hn1 hn2
  have hsum : ∑ q ∈ t, labelWeight q = (∑ q ∈ s, labelWeight q) + ∑ q ∈ t \ s, labelWeight q := by
    have hsdiff := Finset.sum_sdiff (f := labelWeight) hst
    omega
  have hn2' : n ≤ ((∑ q ∈ s, labelWeight q) - E) + ∑ q ∈ t \ s, labelWeight q := by omega
  exact hmain n hn1 hn2'

/-! ### The margin -/

/-- **Margin for a superset.**  If `w + 2E ≤ (capacity of `D₀` below `w`) + 1` for every `w ≥ Y`,
then the propagation margin holds for every `D ⊇ D₀`. -/
theorem margin_of_subset {D₀ D : Finset ℕ} (k E Y : ℕ) (hsub : D₀ ⊆ D)
    (hmarg : ∀ w : ℕ, Y ≤ w → w + 2 * E ≤ (∑ q ∈ labelsBelow D₀ k w, labelWeight q) + 1) :
    ∀ M : ℕ, Y ≤ M → ∀ p ∈ labelsBelow D k (M + 1), Y ≤ labelWeight p →
      labelWeight p + 2 * E ≤
        (∑ q ∈ (labelsBelow D k (M + 1)).filter (fun q ↦ labelWeight q < labelWeight p),
          labelWeight q) + 1 := by
  intro M hM p hp hYp
  set w := labelWeight p
  have hp' := mem_labelsBelow hp
  have hsub1 : labelsBelow D₀ k w ⊆
      (labelsBelow D k (M + 1)).filter (fun q ↦ labelWeight q < w) := by
    intro q hq
    have hq' := mem_labelsBelow hq
    refine Finset.mem_filter.mpr ⟨?_, hq'.2.2⟩
    rw [labelsBelow, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hsub hq'.1, ?_⟩, hq'.2.1, ?_⟩
    · rw [Finset.mem_range]
      unfold labelsBelow at hq
      have hq2 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2
      omega
    · have hwM : w < M + 1 := hp'.2.2
      omega
  have hsum : (∑ q ∈ labelsBelow D₀ k w, labelWeight q) ≤
      ∑ q ∈ (labelsBelow D k (M + 1)).filter (fun q ↦ labelWeight q < w), labelWeight q :=
    Finset.sum_le_sum_of_subset hsub1
  have := hmarg w hYp
  omega

/-- **Margin from the capacity bound.**  If `σ(D₀) > 1` then the margin of `D₀` holds for every
`w ≥ W₀`, as soon as `W₀ · (σ − 1) ≥ ∑_d d^k/(d−1) + 2E − 1`. -/
theorem margin_of_capacity {D₀ : Finset ℕ} (hD₀ : ∀ d ∈ D₀, 2 ≤ d) (k E W₀ : ℕ) (hW₁ : 1 ≤ W₀)
    (hσ : 1 < ∑ d ∈ D₀, (d - 1 : ℚ)⁻¹)
    (hW₀ : (∑ d ∈ D₀, (d ^ k : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (E : ℚ) - 1 ≤
      (W₀ : ℚ) * ((∑ d ∈ D₀, (d - 1 : ℚ)⁻¹) - 1)) :
    ∀ w : ℕ, W₀ ≤ w → w + 2 * E ≤ (∑ q ∈ labelsBelow D₀ k w, labelWeight q) + 1 := by
  intro w hw
  have hw1 : 1 ≤ w := by omega
  have hcap := capacity_labelsBelow hD₀ k w hw1
  set σ := ∑ d ∈ D₀, (d - 1 : ℚ)⁻¹
  set B := ∑ d ∈ D₀, (d ^ k : ℚ) * (d - 1 : ℚ)⁻¹
  have hσ1 : 0 ≤ σ - 1 := by linarith
  have h1 : (W₀ : ℚ) * (σ - 1) ≤ (w : ℚ) * (σ - 1) := by
    have : (W₀ : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw
    nlinarith
  have h2 : (w : ℚ) + 2 * (E : ℚ) ≤ (w : ℚ) * σ - B + 1 := by linarith
  have h4 : (w : ℚ) + 2 * (E : ℚ) ≤
      ((∑ q ∈ labelsBelow D₀ k w, labelWeight q : ℕ) : ℚ) + 1 := by linarith
  exact_mod_cast h4

/-- **The margin only has to be checked at the label weights.**  The capacity below `w` is a step
function of `w` which jumps at the label weights, so on `[Y, W₀)` it is enough to check the
endpoints `Y`, `W₀ − 1` and the label weights of `D₀` in the range. -/
theorem margin_of_jumps {D₀ : Finset ℕ} (hD₀ : ∀ d ∈ D₀, 2 ≤ d) (k E Y W₀ : ℕ)
    (hfin : ∀ w : ℕ, Y ≤ w → w < W₀ →
      (w = Y ∨ w + 1 = W₀ ∨ ∃ q ∈ labelsBelow D₀ k W₀, labelWeight q = w) →
      w + 2 * E ≤ (∑ q ∈ labelsBelow D₀ k w, labelWeight q) + 1) :
    ∀ w : ℕ, Y ≤ w → w < W₀ → w + 2 * E ≤ (∑ q ∈ labelsBelow D₀ k w, labelWeight q) + 1 := by
  have hmain : ∀ d : ℕ, ∀ w : ℕ, Y ≤ w → w < W₀ → W₀ - 1 - w ≤ d →
      w + 2 * E ≤ (∑ q ∈ labelsBelow D₀ k w, labelWeight q) + 1 := by
    intro d
    induction d with
    | zero =>
      intro w hw1 hw2 hd
      have hweq : w + 1 = W₀ := by omega
      exact hfin w hw1 hw2 (Or.inr (Or.inl hweq))
    | succ d ih =>
      intro w hw1 hw2 hd
      by_cases hjump : w = Y ∨ w + 1 = W₀ ∨ ∃ q ∈ labelsBelow D₀ k W₀, labelWeight q = w
      · exact hfin w hw1 hw2 hjump
      · have hw3 : w + 1 < W₀ := by omega
        have hY1 : Y ≤ w + 1 := by omega
        have hd1 : W₀ - 1 - (w + 1) ≤ d := by omega
        have ih' := ih (w + 1) hY1 hw3 hd1
        have hS : (∑ q ∈ labelsBelow D₀ k (w + 1), labelWeight q) =
            (∑ q ∈ labelsBelow D₀ k w, labelWeight q) := by
          have hsubw : labelsBelow D₀ k w ⊆ labelsBelow D₀ k (w + 1) := by
            intro q hq
            have hq1 := mem_labelsBelow hq
            exact labelsBelow_mono_of_lt hq (by omega) (by omega)
          have hempty : labelsBelow D₀ k (w + 1) \ labelsBelow D₀ k w = ∅ := by
            rw [Finset.sdiff_eq_empty_iff_subset]
            intro q hq
            by_contra hq'
            have hq1 := mem_labelsBelow hq
            have hwq : labelWeight q = w := by
              have hlt : labelWeight q < w + 1 := hq1.2.2
              by_contra hne
              have : labelWeight q < w := by omega
              exact hq' (labelsBelow_of_lt hD₀ hq this)
            have hqW : q ∈ labelsBelow D₀ k W₀ :=
              labelsBelow_mono_of_lt hq (by omega) (by omega)
            exact hjump (Or.inr (Or.inr ⟨q, hqW, hwq⟩))
          have hsdiff := Finset.sum_sdiff (f := labelWeight) hsubw
          rw [hempty, Finset.sum_empty, zero_add] at hsdiff
          exact hsdiff.symm
        omega
  intro w hw1 hw2
  exact hmain (W₀ - 1 - w) w hw1 hw2 le_rfl

/-- Variant of `margin_of_jumps` with an explicit list of the label weights to check. -/
theorem margin_of_jump_list {D₀ : Finset ℕ} (hD₀ : ∀ d ∈ D₀, 2 ≤ d) (k E Y W₀ : ℕ) (L : List ℕ)
    (hL : ∀ w : ℕ, Y ≤ w → w < W₀ → (∃ q ∈ labelsBelow D₀ k W₀, labelWeight q = w) → w ∈ L)
    (hfin : ∀ w ∈ L, w + 2 * E ≤ (∑ q ∈ labelsBelow D₀ k w, labelWeight q) + 1)
    (hY : Y + 2 * E ≤ (∑ q ∈ labelsBelow D₀ k Y, labelWeight q) + 1)
    (hW : W₀ - 1 + 2 * E ≤ (∑ q ∈ labelsBelow D₀ k (W₀ - 1), labelWeight q) + 1) :
    ∀ w : ℕ, Y ≤ w → w < W₀ → w + 2 * E ≤ (∑ q ∈ labelsBelow D₀ k w, labelWeight q) + 1 := by
  refine margin_of_jumps hD₀ k E Y W₀ ?_
  intro w hw1 hw2 hjump
  rcases hjump with rfl | hw | ⟨q, hq, hqw⟩
  · exact hY
  · have hw' : w = W₀ - 1 := by omega
    rw [hw']
    exact hW
  · exact hfin w (hL w hw1 hw2 ⟨q, hq, hqw⟩)

/-! ### The packaged criterion -/

/-- **Seed-plus-margin criterion.**  Let `D₀ ⊆ D`.  Suppose that at the cap `Y`

* the subset sums of `labelsBelow D₀ k Y` contain `[E, C₀ − E]`;
* every label of `D` below `Y` which is not a label of `D₀` has weight `w` with
  `w + E ≤ C₀ − E + 1`;
* for every `w ≥ Y` the capacity of `D₀` below `w` is at least `w + 2E − 1`.

Then every sufficiently large integer is a sum of distinct powers of elements of `D` with
exponents at least `k`. -/
theorem eventually_of_seed_family {D₀ D : Finset ℕ} (hD : ∀ d ∈ D, 2 ≤ d) (hsub : D₀ ⊆ D)
    (hne : D₀.Nonempty) (k E Y : ℕ)
    (hseed : ∀ n, E ≤ n → n + E ≤ ∑ q ∈ labelsBelow D₀ k Y, labelWeight q →
      ∃ u ⊆ labelsBelow D₀ k Y, ∑ q ∈ u, labelWeight q = n)
    (hgap : ∀ p ∈ labelsBelow D k Y \ labelsBelow D₀ k Y,
      labelWeight p + E ≤ (∑ q ∈ labelsBelow D₀ k Y, labelWeight q) - E + 1)
    (hmarg : ∀ w : ℕ, Y ≤ w → w + 2 * E ≤ (∑ q ∈ labelsBelow D₀ k w, labelWeight q) + 1) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k :=
  eventually_of_cap_cover hD (hne.mono hsub) k E Y
    (cap_cover_of_seed k Y E hsub hseed hgap) (margin_of_subset k E Y hsub hmarg)

/-- The same criterion with a uniform bound on the extra labels: it is enough that
`Y + 2E ≤ C₀ + 2` (every label of `D` below `Y` has weight `< Y`). -/
theorem eventually_of_seed_family' {D₀ D : Finset ℕ} (hD : ∀ d ∈ D, 2 ≤ d) (hsub : D₀ ⊆ D)
    (hne : D₀.Nonempty) (k E Y : ℕ)
    (hE : E ≤ ∑ q ∈ labelsBelow D₀ k Y, labelWeight q)
    (hseed : ∀ n, E ≤ n → n + E ≤ ∑ q ∈ labelsBelow D₀ k Y, labelWeight q →
      ∃ u ⊆ labelsBelow D₀ k Y, ∑ q ∈ u, labelWeight q = n)
    (hgap : Y + 2 * E ≤ (∑ q ∈ labelsBelow D₀ k Y, labelWeight q) + 2)
    (hmarg : ∀ w : ℕ, Y ≤ w → w + 2 * E ≤ (∑ q ∈ labelsBelow D₀ k w, labelWeight q) + 1) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k := by
  refine eventually_of_seed_family hD hsub hne k E Y hseed ?_ hmarg
  intro p hp
  have hp' := mem_labelsBelow (Finset.mem_sdiff.mp hp).1
  have hE' := hE
  omega

/-- The same criterion with the margin split into the capacity range `w ≥ W₀` and a finite check
on `[Y, W₀)` at the label weights of `D₀`. -/
theorem eventually_of_seed_family_capacity {D₀ D : Finset ℕ}
    (hD : ∀ d ∈ D, 2 ≤ d) (hD₀ : ∀ d ∈ D₀, 2 ≤ d) (hsub : D₀ ⊆ D) (hne : D₀.Nonempty)
    (k E Y W₀ : ℕ)
    (hE : E ≤ ∑ q ∈ labelsBelow D₀ k Y, labelWeight q)
    (hseed : ∀ n, E ≤ n → n + E ≤ ∑ q ∈ labelsBelow D₀ k Y, labelWeight q →
      ∃ u ⊆ labelsBelow D₀ k Y, ∑ q ∈ u, labelWeight q = n)
    (hgap : Y + 2 * E ≤ (∑ q ∈ labelsBelow D₀ k Y, labelWeight q) + 2)
    (hσ : 1 < ∑ d ∈ D₀, (d - 1 : ℚ)⁻¹)
    (hW₁ : 1 ≤ W₀)
    (hW₀ : (∑ d ∈ D₀, (d ^ k : ℚ) * (d - 1 : ℚ)⁻¹) + 2 * (E : ℚ) - 1 ≤
      (W₀ : ℚ) * ((∑ d ∈ D₀, (d - 1 : ℚ)⁻¹) - 1))
    (hfin : ∀ w : ℕ, Y ≤ w → w < W₀ →
      (w = Y ∨ w + 1 = W₀ ∨ ∃ q ∈ labelsBelow D₀ k W₀, labelWeight q = w) →
      w + 2 * E ≤ (∑ q ∈ labelsBelow D₀ k w, labelWeight q) + 1) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k := by
  refine eventually_of_seed_family' hD hsub hne k E Y hE hseed hgap ?_
  intro w hw
  by_cases hwW : W₀ ≤ w
  · exact margin_of_capacity hD₀ k E W₀ hW₁ hσ hW₀ w hwW
  · exact margin_of_jumps hD₀ k E Y W₀ hfin w hw (by omega)

end Erdos124.Paper.Criterion
