import Erdos124.Lead.Propagation

/-!
# From the analytic core to arbitrary large integers

This file completes the deterministic part of Section 27 of the paper: assuming
`AnalyticCore D k` (the statement about one prefix interval and the uniform
future margin that the analytic part of the paper establishes), all integers
from `E` on are subset sums of the retained powers.  The final bridge converts
subset sums of labels into membership in the official sumset
`∑ d ∈ D, sumsOfDistinctPowers d k`.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Lead

/-! ## Adding all labels of one weight -/

lemma notMem_labelsBelow_of_mem_newLabels {D : Finset ℕ} {k W : ℕ} {p : ℕ × ℕ}
    (hp : p ∈ newLabels D k W) : p ∉ labelsBelow D k W := by
  intro hx
  simp only [labelsBelow, Finset.mem_filter] at hx
  have hp' := Finset.mem_filter.mp hp
  omega

/-- If `B` consists of new labels (all of weight `W`) and the old prefix already
contains its interval, then one may add all labels in `B`. -/
lemma isGood_union_newLabels {D : Finset ℕ} {k W E : ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hW : 2 ≤ W)
    (hgood : IsGood E (labelsBelow D k W))
    (hmargin : W + 2 * E ≤ capacity D k W + 1) :
    IsGood E (labelsBelow D k (W + 1)) := by
  classical
  rw [labelsBelow_succ hD hW]
  have key : ∀ B : Finset (ℕ × ℕ), B ⊆ newLabels D k W →
      IsGood E (labelsBelow D k W ∪ B) := by
    intro B
    induction B using Finset.induction_on with
    | empty =>
        intro _
        simpa using hgood
    | insert p B hpB ih =>
        intro hsub
        have hpNew : p ∈ newLabels D k W := hsub (Finset.mem_insert_self p B)
        have hBsub : B ⊆ newLabels D k W := (Finset.subset_insert p B).trans hsub
        have hpnotLab : p ∉ labelsBelow D k W :=
          notMem_labelsBelow_of_mem_newLabels hpNew
        have hpnot : p ∉ labelsBelow D k W ∪ B := by
          rw [Finset.mem_union, not_or]
          exact ⟨hpnotLab, hpB⟩
        have hdisj : Disjoint (labelsBelow D k W) B := by
          rw [Finset.disjoint_left]
          intro x hx hxB
          exact notMem_labelsBelow_of_mem_newLabels (hBsub hxB) hx
        have hsumu : ∑ x ∈ labelsBelow D k W ∪ B, x.1 ^ x.2
            = capacity D k W + ∑ x ∈ B, x.1 ^ x.2 := by
          unfold capacity
          rw [Finset.sum_union hdisj]
        have hpw : p.1 ^ p.2 = W := (Finset.mem_filter.mp hpNew).2.2
        have hmargin' : p.1 ^ p.2 + 2 * E
            ≤ (∑ x ∈ labelsBelow D k W ∪ B, x.1 ^ x.2) + 1 := by
          rw [hsumu, hpw]
          omega
        have hgoodIns := isGood_insert hpnot (ih hBsub) hmargin'
        have hset : insert p (labelsBelow D k W ∪ B)
            = labelsBelow D k W ∪ insert p B := by
          ext x
          simp only [Finset.mem_insert, Finset.mem_union]
          tauto
        rw [hset] at hgoodIns
        exact hgoodIns
  exact key (newLabels D k W) (subset_refl _)

/-! ## Monotonicity and unboundedness of the capacity -/

lemma labelsBelow_mono {D : Finset ℕ} {k W W' : ℕ} (h : W ≤ W') :
    labelsBelow D k W ⊆ labelsBelow D k W' := by
  intro p hp
  simp only [labelsBelow, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
  exact ⟨⟨hp.1.1, lt_of_lt_of_le hp.1.2 h⟩, hp.2.1, lt_of_lt_of_le hp.2.2 h⟩

lemma capacity_mono {D : Finset ℕ} {k W W' : ℕ} (h : W ≤ W') :
    capacity D k W ≤ capacity D k W' := by
  unfold capacity
  exact Finset.sum_le_sum_of_subset_of_nonneg (labelsBelow_mono h)
    (fun _ _ _ => Nat.zero_le _)

/-- A single row supplies at least its largest power below the cutoff. -/
lemma capacity_ge_pow {D : Finset ℕ} {k d N : ℕ}
    (hdD : d ∈ D) (hd : 2 ≤ d) (hkN : k ≤ N) :
    d ^ N ≤ capacity D k (d ^ N + 1) := by
  classical
  let T : Finset (ℕ × ℕ) := (Finset.Icc k N).image (fun i => (d, i))
  have hTsub : T ⊆ labelsBelow D k (d ^ N + 1) := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, hiI, rfl⟩
    rcases Finset.mem_Icc.mp hiI with ⟨hki, hiN⟩
    have hiW : i < d ^ N + 1 := by
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · omega
      · calc i < 2 ^ i := Nat.lt_two_pow_self
          _ ≤ d ^ i := Nat.pow_le_pow_left hd i
          _ ≤ d ^ N := Nat.pow_le_pow_right (by omega) hiN
          _ < d ^ N + 1 := Nat.lt_succ_self _
    have hpi : d ^ i < d ^ N + 1 :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hiN) (Nat.lt_succ_self _)
    simp only [labelsBelow, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨hdD, hiW⟩, hki, hpi⟩
  have hTsum : ∑ p ∈ T, p.1 ^ p.2 = ∑ i ∈ Finset.Icc k N, d ^ i := by
    dsimp only [T]
    have hinj : Set.InjOn (fun i => (d, i)) ((Finset.Icc k N : Finset ℕ) : Set ℕ) := by
      intro i _ j _ hij
      exact (Prod.mk.inj hij).2
    rw [Finset.sum_image hinj]
  have hle : ∑ p ∈ T, p.1 ^ p.2 ≤ capacity D k (d ^ N + 1) := by
    unfold capacity
    exact Finset.sum_le_sum_of_subset_of_nonneg hTsub (fun _ _ _ => Nat.zero_le _)
  have hge : d ^ N ≤ ∑ i ∈ Finset.Icc k N, d ^ i :=
    Finset.single_le_sum (fun i _ => Nat.zero_le (d ^ i))
      (Finset.mem_Icc.mpr ⟨hkN, le_rfl⟩)
  calc d ^ N ≤ ∑ i ∈ Finset.Icc k N, d ^ i := hge
    _ = ∑ p ∈ T, p.1 ^ p.2 := hTsum.symm
    _ ≤ capacity D k (d ^ N + 1) := hle

lemma capacity_unbounded {D : Finset ℕ} {k : ℕ}
    (hDne : D.Nonempty) (hD2 : ∀ d ∈ D, 2 ≤ d) :
    ∀ M : ℕ, ∃ W, M ≤ capacity D k W := by
  intro M
  obtain ⟨d, hdD⟩ := hDne
  refine ⟨d ^ max k M + 1, ?_⟩
  have h1 : d ^ max k M ≤ capacity D k (d ^ max k M + 1) :=
    capacity_ge_pow hdD (hD2 d hdD) (le_max_left k M)
  have h2 : M ≤ d ^ max k M := by
    calc M ≤ 2 ^ M := le_of_lt Nat.lt_two_pow_self
      _ ≤ d ^ M := Nat.pow_le_pow_left (hD2 d hdD) M
      _ ≤ d ^ max k M := Nat.pow_le_pow_right (by have := hD2 d hdD; omega) (le_max_right k M)
  exact le_trans h2 h1

/-! ## The finite sum bridge -/

/-- A finite choice of subset sums is in the pointwise sum of the sets. -/
lemma sum_mem_sum_set {f : ℕ → Set ℕ} {a : ℕ → ℕ} :
    ∀ D : Finset ℕ, (∀ d ∈ D, a d ∈ f d) →
      (∑ d ∈ D, a d) ∈ ∑ d ∈ D, f d := by
  intro D
  induction D using Finset.induction_on with
  | empty =>
      intro _
      simp
  | insert d G hd ih =>
      intro ha
      have hnum : ∑ e ∈ insert d G, a e = a d + ∑ e ∈ G, a e := Finset.sum_insert hd
      have hset : ∑ e ∈ insert d G, f e = f d + ∑ e ∈ G, f e := Finset.sum_insert hd
      rw [hnum, hset]
      have hda : a d ∈ f d := ha d (Finset.mem_insert_self d G)
      have hG : ∀ e ∈ G, a e ∈ f e := fun e he => ha e (Finset.mem_insert_of_mem he)
      exact Set.mem_add.mpr ⟨a d, hda, ∑ e ∈ G, a e, ih hG, rfl⟩

/-- Subset sums of labels below a cutoff are in the official sumset. -/
lemma labelSubsetSums_subset_sumset {D : Finset ℕ} {k W : ℕ}
    {T : Finset (ℕ × ℕ)} (hT : T ⊆ labelsBelow D k W) :
    labelSubsetSums T ⊆ ∑ d ∈ D, sumsOfDistinctPowers d k := by
  intro n hn
  rcases hn with ⟨s, hsT, rfl⟩
  have hTD : ∀ p ∈ s, p.1 ∈ D ∧ k ≤ p.2 := by
    intro p hp
    have hmem := hT (hsT hp)
    simp only [labelsBelow, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hmem
    exact ⟨hmem.1.1, hmem.2.1⟩
  let a : ℕ → ℕ := fun d => ∑ p ∈ s.filter (fun p => p.1 = d), d ^ p.2
  have ha : ∀ d ∈ D, a d ∈ sumsOfDistinctPowers d k := by
    intro d hd
    refine ⟨(s.filter (fun p => p.1 = d)).image (fun p => p.2), ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_image.mp hi with ⟨p, hp, rfl⟩
      exact (hTD p (Finset.mem_filter.mp hp).1).2
    · dsimp only [a]
      have hinj : Set.InjOn (fun p : ℕ × ℕ => p.2)
          ↑(s.filter (fun p => p.1 = d)) := by
        intro p hp q hq hpq
        have hpd : p.1 = d := (Finset.mem_filter.mp hp).2
        have hqd : q.1 = d := (Finset.mem_filter.mp hq).2
        exact Prod.ext (hpd.trans hqd.symm) hpq
      rw [Finset.sum_image hinj]
  have hsum : ∑ d ∈ D, a d = ∑ p ∈ s, p.1 ^ p.2 := by
    dsimp only [a]
    calc ∑ d ∈ D, ∑ p ∈ s.filter (fun p => p.1 = d), d ^ p.2
        = ∑ d ∈ D, ∑ p ∈ s, if p.1 = d then p.1 ^ p.2 else 0 := by
          apply Finset.sum_congr rfl
          intro d _
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro p _
          by_cases h : p.1 = d <;> simp [h]
      _ = ∑ p ∈ s, ∑ d ∈ D, if p.1 = d then p.1 ^ p.2 else 0 := by
          rw [Finset.sum_comm]
      _ = ∑ p ∈ s, p.1 ^ p.2 := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [Finset.sum_ite_eq]
          simp [(hTD p hp).1]
  have hmem : (∑ d ∈ D, a d) ∈ ∑ d ∈ D, sumsOfDistinctPowers d k :=
    sum_mem_sum_set D ha
  rw [← hsum]
  exact hmem

/-! ## The main combinatorial theorem -/

/-- The propagation argument with explicit `Y, E`: if the prefix is good at `Y`
and the margin condition holds from `Y` on, then every `n ≥ E` is represented. -/
theorem mem_sumset_of_prefix {D : Finset ℕ} {k : ℕ} {Y E : ℕ}
    (hD3 : ∀ d ∈ D, 3 ≤ d) (hDne : D.Nonempty)
    (hY : 2 ≤ Y)
    (hgoodY : IsGood E (labelsBelow D k Y))
    (hmargin : ∀ W, Y ≤ W →
      (∃ p : ℕ × ℕ, p.1 ∈ D ∧ k ≤ p.2 ∧ p.1 ^ p.2 = W) →
      W + 2 * E ≤ capacity D k W + 1) :
    ∀ n, E ≤ n → n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k := by
  have hD2 : ∀ d ∈ D, 2 ≤ d := fun d hd => le_trans (by omega) (hD3 d hd)
  have hAll : ∀ n : ℕ, IsGood E (labelsBelow D k (Y + n)) := by
    intro n
    induction n with
    | zero => simpa using hgoodY
    | succ n ih =>
        change IsGood E (labelsBelow D k ((Y + n) + 1))
        have hWY : Y ≤ Y + n := Nat.le_add_right Y n
        have hW2 : 2 ≤ Y + n := le_trans hY hWY
        rcases Finset.eq_empty_or_nonempty (newLabels D k (Y + n)) with hempty | hne
        · rw [labelsBelow_succ hD3 hW2, hempty, Finset.union_empty]
          exact ih
        · obtain ⟨p, hp⟩ := hne
          have hpData := Finset.mem_filter.mp hp
          have hpD : p.1 ∈ D := (Finset.mem_product.mp hpData.1).1
          have hpk : k ≤ p.2 := hpData.2.1
          have hpw : p.1 ^ p.2 = Y + n := hpData.2.2
          have hm : Y + n + 2 * E ≤ capacity D k (Y + n) + 1 :=
            hmargin (Y + n) hWY ⟨p, hpD, hpk, hpw⟩
          exact isGood_union_newLabels hD3 hW2 ih hm
  intro n hn
  obtain ⟨W0, hW0⟩ := capacity_unbounded (D := D) (k := k) hDne hD2 (n + E)
  let W := max W0 Y
  have hYW : Y ≤ W := le_max_right W0 Y
  have hcapW : n + E ≤ capacity D k W :=
    le_trans hW0 (capacity_mono (D := D) (k := k) (le_max_left W0 Y))
  have hgoodW : IsGood E (labelsBelow D k W) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hYW
    have hgm := hAll m
    rw [hm]
    exact hgm
  have hmem : n ∈ labelSubsetSums (labelsBelow D k W) := hgoodW n hn hcapW
  exact labelSubsetSums_subset_sumset (D := D) (k := k) (W := W) (subset_refl _) hmem

/-- **Core to main**: the analytic core implies eventual coverage. -/
theorem eventually_of_analyticCore {D : Finset ℕ} {k : ℕ}
    (hD3 : ∀ d ∈ D, 3 ≤ d) (hDne : D.Nonempty)
    (hcore : AnalyticCore D k) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k := by
  obtain ⟨Y, E, hY, hgoodY, hmargin⟩ := hcore
  rw [Filter.eventually_atTop]
  exact ⟨E, mem_sumset_of_prefix hD3 hDne hY hgoodY hmargin⟩

/-- The main theorem in the exact shape of `Erdos124.erdos124_ne_zero`, with the
single isolated hypothesis `AnalyticCore D k`.  This is the complete deterministic
reduction: proving `AnalyticCore` (the content of Sections 2–26 of the paper)
discharges the main theorem. -/
theorem erdos124_ne_zero_of_core :
    ∀ k ≠ 0, ∀ D : Finset ℕ, (∀ d ∈ D, 3 ≤ d) →
      1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹ → D.gcd id = 1 →
      AnalyticCore D k →
      ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k := by
  intro k _hk D hD3 hσ _hD hcore
  have hne : D.Nonempty := by
    by_contra h
    have hempty : D = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    rw [hempty] at hσ
    norm_num at hσ
  exact eventually_of_analyticCore hD3 hne hcore

end Erdos124.Lead
