import Erdos124.Propagation

/-!
# Section 27: a genuinely general class of `D`

This file proves the `k = 1` case of Erdős 124 for **every** `D ⊇ {3, 4, 5, 6}` with all
elements `≥ 3`, and for every `D ⊇ {3, 4, 6, 7}` with all elements `≥ 3`.  It also proves the
`k = 2` case for every `D ⊇ {3, 4, 5, 6}` with all elements `≥ 3`.

* `erdos124_of_contains_3456` — `D ⊇ {3, 4, 5, 6}`, cutoff `k = 1`;
* `erdos124_of_contains_3467` — `D ⊇ {3, 4, 6, 7}`, cutoff `k = 1`;
* `erdos124_of_contains_3456_k2` — `D ⊇ {3, 4, 5, 6}`, cutoff `k = 2`.

The argument is the deterministic reduction `Erdos124.eventually_of_cap_cover`, applied with a
fixed family `D'` and a fixed cap `Y`:

1. **Cap cover.**  A concrete certificate `Covers (labelsBelow D' k Y) E T` is built from a small
   seed by repeated single-label insertions (`covers_of_insert`) and, for the `3467` family, by
   shifted intervals (`covers_shift`).  The remaining labels of the general `D` are absorbed by
   `covers_of_superset`, because every extra label below `Y` has weight `< Y ≤ T − E + 1`.
2. **Margin.**  The filtered prefix of the general `D` dominates the prefix of the fixed family
   (`prefix_ge_powSumFrom`), and the fixed family satisfies the required inequality by
   `capacity_labelsBelow` above an explicit threshold `W₀ ≤ Y`.

No `sorry`, `admit`, custom `axiom` or `native_decide` is used.
-/

open Filter
open scoped Pointwise

namespace Erdos124.Paper

open Erdos124

/-! ## Interval certificates for subset sums of labels -/

/-- The subset sums of `s` contain the interval `[a, T]`. -/
def Covers (s : Finset (ℕ × ℕ)) (a T : ℕ) : Prop :=
  ∀ n, a ≤ n → n ≤ T → n ∈ labelSums s

theorem covers_mono {s t : Finset (ℕ × ℕ)} {a T : ℕ} (h : s ⊆ t) (hc : Covers s a T) :
    Covers t a T := by
  intro n hn1 hn2
  obtain ⟨u, hu, hsum⟩ := hc n hn1 hn2
  exact ⟨u, hu.trans h, hsum⟩

/-- Adding one label of weight `w ≤ T − a + 1` extends the covered interval by `w`. -/
theorem covers_of_insert {s : Finset (ℕ × ℕ)} {p : ℕ × ℕ} {a T : ℕ} (hp : p ∉ s)
    (hc : Covers s a T) (hw : labelWeight p + a ≤ T + 1) :
    Covers (insert p s) a (T + labelWeight p) := by
  intro n hn1 hn2
  by_cases hnT : n ≤ T
  · obtain ⟨u, hu, hsum⟩ := hc n hn1 hnT
    exact ⟨u, hu.trans (Finset.subset_insert p s), hsum⟩
  · have hn3 : a ≤ n - labelWeight p := by omega
    have hn4 : n - labelWeight p ≤ T := by omega
    obtain ⟨u, hu, hsum⟩ := hc (n - labelWeight p) hn3 hn4
    refine ⟨insert p u, ?_, ?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with hqp | hq
      · rw [hqp]
        exact Finset.mem_insert_self p s
      · exact Finset.mem_insert_of_mem (hu hq)
    · rw [Finset.sum_insert (fun h ↦ hp (hu h)), hsum]
      omega

/-- All the labels of `t` outside `s` can be added at once as long as each of them has weight
`≤ T − a + 1`. -/
theorem covers_of_superset {s : Finset (ℕ × ℕ)} {a T : ℕ} (hc : Covers s a T) :
    ∀ t : Finset (ℕ × ℕ), s ⊆ t → (∀ p ∈ t \ s, labelWeight p + a ≤ T + 1) →
      Covers t a (T + ∑ p ∈ t \ s, labelWeight p) := by
  intro t
  refine Finset.strongInductionOn
    (p := fun t ↦ s ⊆ t → (∀ p ∈ t \ s, labelWeight p + a ≤ T + 1) →
      Covers t a (T + ∑ p ∈ t \ s, labelWeight p)) t ?_
  intro t ih hst hw
  by_cases hts : t \ s = ∅
  · have hteq : t = s := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp hts) hst
    subst hteq
    simpa using hc
  · obtain ⟨p, hp⟩ := Finset.ne_empty_iff_nonempty.mp hts
    have hpt : p ∈ t := (Finset.mem_sdiff.mp hp).1
    have hps : p ∉ s := (Finset.mem_sdiff.mp hp).2
    set t' := t.erase p
    have ht'sub : t' ⊂ t := Finset.erase_ssubset hpt
    have hst' : s ⊆ t' := fun q hq ↦ Finset.mem_erase.mpr ⟨fun h ↦ hps (h ▸ hq), hst hq⟩
    have hw' : ∀ q ∈ t' \ s, labelWeight q + a ≤ T + 1 := fun q hq ↦
      hw q (Finset.mem_sdiff.mpr ⟨Finset.mem_of_mem_erase (Finset.mem_sdiff.mp hq).1,
        (Finset.mem_sdiff.mp hq).2⟩)
    have iht := ih t' ht'sub hst' hw'
    have hpnot' : p ∉ t' := Finset.notMem_erase p t
    have hpnot : p ∉ t' \ s := fun h ↦ hpnot' (Finset.mem_sdiff.mp h).1
    have hsdiff : t \ s = insert p (t' \ s) := by
      ext q
      simp only [Finset.mem_sdiff, Finset.mem_insert, t', Finset.mem_erase]
      constructor
      · rintro ⟨hq, hqs⟩
        by_cases hqp : q = p
        · exact Or.inl hqp
        · exact Or.inr ⟨⟨hqp, hq⟩, hqs⟩
      · rintro (hqp | ⟨⟨_, hq⟩, hqs⟩)
        · rw [hqp]; exact ⟨hpt, hps⟩
        · exact ⟨hq, hqs⟩
    have hsum : ∑ q ∈ t \ s, labelWeight q = labelWeight p + ∑ q ∈ t' \ s, labelWeight q := by
      rw [hsdiff, Finset.sum_insert hpnot]
    have hcov := covers_of_insert hpnot' iht (by have := hw p hp; omega)
    have hins : insert p t' = t := Finset.insert_erase hpt
    rw [hins] at hcov
    have hT : T + ∑ q ∈ t' \ s, labelWeight q + labelWeight p =
        T + ∑ q ∈ t \ s, labelWeight q := by
      rw [hsum]; omega
    rw [hT] at hcov
    exact hcov

/-! ### Shifted intervals -/

theorem labelSums_add_of_disjoint {A B : Finset (ℕ × ℕ)} (h : Disjoint A B) {x y : ℕ}
    (hx : x ∈ labelSums A) (hy : y ∈ labelSums B) : x + y ∈ labelSums (A ∪ B) := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  refine ⟨u ∪ v, Finset.union_subset_union hu hv, ?_⟩
  have huv : Disjoint u v := h.mono hu hv
  rw [Finset.sum_union huv]

/-- If `A` covers `[a, T]` and `b` is a subset sum of a disjoint `B`, then `A ∪ B` covers
`[a + b, T + b]`. -/
theorem covers_shift {A B : Finset (ℕ × ℕ)} (h : Disjoint A B) {a T b : ℕ}
    (hA : Covers A a T) (hb : b ∈ labelSums B) : Covers (A ∪ B) (a + b) (T + b) := by
  intro n hn1 hn2
  have hn3 : a ≤ n - b := by omega
  have hn4 : n - b ≤ T := by omega
  have hmem := labelSums_add_of_disjoint h (hA (n - b) hn3 hn4) hb
  have hnb : n - b + b = n := by omega
  rw [hnb] at hmem
  exact hmem

/-- Two intervals with a common left end merge. -/
theorem covers_of_two {s t u : Finset (ℕ × ℕ)} {a T₁ T₂ : ℕ} (h : s ⊆ u) (h' : t ⊆ u)
    (hs : Covers s a T₁) (ht : Covers t a T₂) :
    Covers u a (max T₁ T₂) := by
  intro n hn1 hn2
  by_cases hn : n ≤ T₁
  · exact (covers_mono h hs) n hn1 hn
  · exact (covers_mono h' ht) n hn1 (by omega)

/-- Two overlapping intervals with different left ends merge. -/
theorem covers_merge {s t u : Finset (ℕ × ℕ)} {a₁ a₂ T₁ T₂ : ℕ} (h : s ⊆ u) (h' : t ⊆ u)
    (hgap : a₂ ≤ T₁ + 1) (hs : Covers s a₁ T₁) (ht : Covers t a₂ T₂) :
    Covers u a₁ (max T₁ T₂) := by
  intro n hn1 hn2
  by_cases hn : n ≤ T₁
  · exact (covers_mono h hs) n hn1 hn
  · exact (covers_mono h' ht) n (by omega) (by omega)

/-- A shifted interval, transferred to a larger set. -/
theorem covers_shift_of_subset {A B A' : Finset (ℕ × ℕ)} (h : Disjoint A B)
    (hA' : A ∪ B ⊆ A') {a T b : ℕ} (hA : Covers A a T) (hb : b ∈ labelSums B) :
    Covers A' (a + b) (T + b) := covers_mono hA' (covers_shift h hA hb)

/-! ## From a fixed family to a general `D` -/

theorem labelsBelow_subset_of_subset {D D' : Finset ℕ} {k M : ℕ} (h : D' ⊆ D) :
    labelsBelow D' k M ⊆ labelsBelow D k M := by
  intro p hp
  simp only [labelsBelow, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
  exact ⟨⟨h hp.1.1, hp.1.2⟩, hp.2.1, hp.2.2⟩

/-- The exponent range in `labelsBelow` can be truncated to `J` as soon as `d ^ J ≥ M` for every
`d ∈ D`. -/
theorem labelsBelow_eq_range {D : Finset ℕ} (hD : ∀ d ∈ D, 2 ≤ d) {k M J : ℕ}
    (hJ : ∀ d ∈ D, M ≤ d ^ J) :
    labelsBelow D k M = (D ×ˢ Finset.range J).filter (fun p ↦ k ≤ p.2 ∧ labelWeight p < M) := by
  ext p
  simp only [labelsBelow, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨hd, _⟩, hk, hlt⟩
    refine ⟨⟨hd, ?_⟩, hk, hlt⟩
    by_contra hge
    have h1 : p.1 ^ J ≤ p.1 ^ p.2 :=
      Nat.pow_le_pow_right (by have := hD p.1 hd; omega) (by omega)
    have h2 := hJ p.1 hd
    have h3 : labelWeight p = p.1 ^ p.2 := rfl
    omega
  · rintro ⟨⟨hd, _⟩, hk, hlt⟩
    refine ⟨⟨hd, ?_⟩, hk, hlt⟩
    have h1 : p.2 < p.1 ^ p.2 := Nat.lt_pow_self (by have := hD p.1 hd; omega)
    have h3 : labelWeight p = p.1 ^ p.2 := rfl
    omega

/-- A cap-cover certificate for the fixed family `D'` transfers to every `D ⊇ D'`, provided the
extra labels below `Y` are small enough to be absorbed. -/
theorem cap_cover_transfer {D' D : Finset ℕ} {k Y E T : ℕ} (hsub : D' ⊆ D)
    (hseed : Covers (labelsBelow D' k Y) E T)
    (hC : ∑ q ∈ labelsBelow D' k Y, labelWeight q = T + E)
    (hY : Y + E ≤ T + 2) :
    ∀ n, E ≤ n → n + E ≤ ∑ q ∈ labelsBelow D k Y, labelWeight q →
      ∃ u ⊆ labelsBelow D k Y, ∑ q ∈ u, labelWeight q = n := by
  set s := labelsBelow D' k Y
  set t := labelsBelow D k Y
  have hst : s ⊆ t := labelsBelow_subset_of_subset hsub
  have hw : ∀ p ∈ t \ s, labelWeight p + E ≤ T + 1 := by
    intro p hp
    have hp' := mem_labelsBelow (Finset.mem_sdiff.mp hp).1
    have := hp'.2.2
    omega
  have hcov : Covers t E (T + ∑ p ∈ t \ s, labelWeight p) := covers_of_superset hseed t hst hw
  intro n hn1 hn2
  have hsum : ∑ q ∈ t, labelWeight q = (T + E) + ∑ p ∈ t \ s, labelWeight p := by
    have hsd : ∑ p ∈ t \ s, labelWeight p + ∑ q ∈ s, labelWeight q = ∑ q ∈ t, labelWeight q :=
      Finset.sum_sdiff hst
    omega
  have hn3 : n ≤ T + ∑ p ∈ t \ s, labelWeight p := by omega
  exact hcov n hn1 hn3

/-- The filtered prefix of a general `D` dominates the prefix of a fixed subfamily `D'`. -/
theorem prefix_ge_labelsBelow {D' D : Finset ℕ} {k M w : ℕ} (hsub : D' ⊆ D)
    (hw : w ≤ M) :
    ∑ q ∈ labelsBelow D' k w, labelWeight q ≤
      ∑ q ∈ (labelsBelow D k M).filter (fun q ↦ labelWeight q < w), labelWeight q := by
  have h1 : ∑ q ∈ labelsBelow D' k w, labelWeight q = ∑ d ∈ D', powSumFrom d k w := by
    simpa [labelWeight, powSumFrom] using (sum_labelsBelow D' k w (fun d j ↦ d ^ j))
  have h2 : ∑ d ∈ D', powSumFrom d k w ≤ ∑ d ∈ D, powSumFrom d k w :=
    Finset.sum_le_sum_of_subset hsub
  have h3 : ∑ d ∈ D, powSumFrom d k w ≤
      ∑ q ∈ (labelsBelow D k M).filter (fun q ↦ labelWeight q < w), labelWeight q :=
    prefix_ge_powSumFrom k M w hw
  omega

/-- The margin for a general `D` from a margin for a fixed subfamily. -/
theorem margin_of_fixed_family {D' D : Finset ℕ} {k Y E : ℕ} (hsub : D' ⊆ D)
    (hmarg : ∀ w, Y ≤ w → w + 2 * E - 1 ≤ ∑ q ∈ labelsBelow D' k w, labelWeight q) :
    ∀ M : ℕ, Y ≤ M → ∀ p ∈ labelsBelow D k (M + 1), Y ≤ labelWeight p →
      labelWeight p + 2 * E ≤
        (∑ q ∈ (labelsBelow D k (M + 1)).filter (fun q ↦ labelWeight q < labelWeight p),
          labelWeight q) + 1 := by
  intro M hM p hp hYp
  have hp' := mem_labelsBelow hp
  have hpref : ∑ q ∈ labelsBelow D' k (labelWeight p), labelWeight q ≤
      ∑ q ∈ (labelsBelow D k (M + 1)).filter (fun q ↦ labelWeight q < labelWeight p),
        labelWeight q :=
    prefix_ge_labelsBelow hsub (le_of_lt hp'.2.2)
  have h1 := hmarg (labelWeight p) hYp
  omega

/-- A sufficient condition for the fixed-family margin above a threshold `W₀`, from the capacity
bound `capacity_labelsBelow`. -/
theorem margin_of_capacity {D' : Finset ℕ} (hD' : ∀ d ∈ D', 2 ≤ d) {k E W0 : ℕ}
    (hW0 : 1 ≤ W0)
    (hbound : ∀ w : ℕ, W0 ≤ w →
      (w : ℚ) + 2 * (E : ℚ) - 1 ≤
        (w : ℚ) * (∑ d ∈ D', (d - 1 : ℚ)⁻¹) - ∑ d ∈ D', (d ^ k : ℚ) * (d - 1 : ℚ)⁻¹) :
    ∀ w, W0 ≤ w → w + 2 * E - 1 ≤ ∑ q ∈ labelsBelow D' k w, labelWeight q := by
  intro w hw
  have hw1 : 1 ≤ w := by omega
  have hcap := capacity_labelsBelow hD' k w hw1
  have hQ : (w : ℚ) + 2 * (E : ℚ) - 1 ≤ ((∑ q ∈ labelsBelow D' k w, labelWeight q : ℕ) : ℚ) := by
    have := hbound w hw
    linarith
  have hnat : ((w + 2 * E - 1 : ℕ) : ℚ) = (w : ℚ) + 2 * (E : ℚ) - 1 := by
    have h1 : 1 ≤ w + 2 * E := by omega
    rw [Nat.cast_sub h1]
    push_cast
    ring
  rw [← hnat] at hQ
  exact_mod_cast hQ

/-! ## The class `D ⊇ {3, 4, 5, 6}`, cutoff `k = 1` -/

/-- The fixed family. -/
def D3456 : Finset ℕ := {3, 4, 5, 6}

theorem D3456_ge : ∀ d ∈ D3456, 2 ≤ d := by decide

theorem D3456_sigma : ∑ d ∈ D3456, (d - 1 : ℚ)⁻¹ = 77 / 60 := by
  unfold D3456
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Finset.insert_eq, or_self, not_false_eq_true, and_self]
  norm_num

theorem D3456_B : ∑ d ∈ D3456, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 317 / 60 := by
  unfold D3456
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Finset.insert_eq, or_self, not_false_eq_true, and_self]
  norm_num

/-- The igniting seed: the four labels of weight `3, 4, 5, 6`. -/
def S3456 : Finset (ℕ × ℕ) := {(3, 1), (4, 1), (5, 1), (6, 1)}

/-- All labels of `{3, 4, 5, 6}` below `37`. -/
def L3456 : Finset (ℕ × ℕ) :=
  {(3, 1), (4, 1), (5, 1), (6, 1), (3, 2), (4, 2), (5, 2), (6, 2), (3, 3)}

theorem labelsBelow_D3456_37 : labelsBelow D3456 1 37 = L3456 := by decide

theorem seed_3456_aux : ∀ n ∈ Finset.Icc 3 15,
    ∃ u ∈ S3456.powerset, ∑ q ∈ u, labelWeight q = n := by decide

theorem seed_3456 : Covers S3456 3 15 := by
  intro n hn1 hn2
  obtain ⟨u, hu, hsum⟩ := seed_3456_aux n (Finset.mem_Icc.mpr ⟨hn1, hn2⟩)
  exact ⟨u, Finset.mem_powerset.mp hu, hsum⟩

theorem covers_L3456 : Covers L3456 3 128 := by
  have h0 : Covers S3456 3 15 := seed_3456
  have h1 : Covers (insert (3, 2) S3456) 3 24 := covers_of_insert (by decide) h0 (by decide)
  have h2 : Covers (insert (4, 2) (insert (3, 2) S3456)) 3 40 :=
    covers_of_insert (by decide) h1 (by decide)
  have h3 : Covers (insert (5, 2) (insert (4, 2) (insert (3, 2) S3456))) 3 65 :=
    covers_of_insert (by decide) h2 (by decide)
  have h4 : Covers (insert (3, 3) (insert (5, 2) (insert (4, 2) (insert (3, 2) S3456)))) 3 92 :=
    covers_of_insert (by decide) h3 (by decide)
  have h5 : Covers
      (insert (6, 2) (insert (3, 3) (insert (5, 2) (insert (4, 2) (insert (3, 2) S3456))))) 3 128 :=
    covers_of_insert (by decide) h4 (by decide)
  exact covers_mono (by decide) h5

theorem sum_labelsBelow_D3456_37 : ∑ q ∈ labelsBelow D3456 1 37, labelWeight q = 131 := by
  rw [labelsBelow_D3456_37]
  decide

/-- The cap cover at `Y = 37` for every `D ⊇ {3, 4, 5, 6}`. -/
theorem cap_cover_3456 {D : Finset ℕ} (hsub : D3456 ⊆ D) :
    ∀ n, 3 ≤ n → n + 3 ≤ ∑ q ∈ labelsBelow D 1 37, labelWeight q →
      ∃ u ⊆ labelsBelow D 1 37, ∑ q ∈ u, labelWeight q = n := by
  refine cap_cover_transfer (k := 1) (Y := 37) (E := 3) (T := 128) hsub ?_ ?_ (by decide)
  · rw [labelsBelow_D3456_37]
    exact covers_L3456
  · rw [sum_labelsBelow_D3456_37]

theorem bound_3456 : ∀ w : ℕ, 37 ≤ w →
    (w : ℚ) + 2 * (3 : ℚ) - 1 ≤
      (w : ℚ) * (∑ d ∈ D3456, (d - 1 : ℚ)⁻¹) - ∑ d ∈ D3456, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ := by
  intro w hw
  rw [D3456_sigma, D3456_B]
  have : (37 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw
  linarith

/-- **Erdős 124 with cutoff `k = 1` for every `D ⊇ {3, 4, 5, 6}` with all elements `≥ 3`.** -/
theorem erdos124_of_contains_3456 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({3, 4, 5, 6} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  have hsub' : D3456 ⊆ D := hsub
  refine eventually_of_cap_cover (fun d hd ↦ by have := hD d hd; omega)
    ⟨3, hsub (by simp)⟩ 1 3 37 (cap_cover_3456 hsub') ?_
  exact margin_of_fixed_family hsub' (margin_of_capacity D3456_ge (by decide) bound_3456)

/-! ## The class `D ⊇ {3, 4, 6, 7}`, cutoff `k = 1` -/

/-- The fixed family. -/
def D3467 : Finset ℕ := {3, 4, 6, 7}

theorem D3467_ge : ∀ d ∈ D3467, 2 ≤ d := by decide

theorem D3467_sigma : ∑ d ∈ D3467, (d - 1 : ℚ)⁻¹ = 6 / 5 := by
  unfold D3467
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Finset.insert_eq, or_self, not_false_eq_true, and_self]
  norm_num

theorem D3467_B : ∑ d ∈ D3467, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ = 26 / 5 := by
  unfold D3467
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Finset.insert_eq, or_self, not_false_eq_true, and_self]
  norm_num

/-- The igniting seed: the five labels of weight `3, 4, 6, 7, 9`. -/
def A5 : Finset (ℕ × ℕ) := {(3, 1), (4, 1), (6, 1), (7, 1), (3, 2)}

def A6 : Finset (ℕ × ℕ) := insert (4, 2) A5

def A8 : Finset (ℕ × ℕ) := insert (3, 3) (insert (6, 2) A6)

/-- All labels of `{3, 4, 6, 7}` below `271`. -/
def L14 : Finset (ℕ × ℕ) :=
  {(3, 1), (4, 1), (6, 1), (7, 1), (3, 2), (4, 2), (6, 2), (3, 3), (7, 2), (4, 3), (3, 4),
   (6, 3), (3, 5), (4, 4)}

theorem labelsBelow_D3467_271 : labelsBelow D3467 1 271 = L14 := by
  rw [labelsBelow_eq_range D3467_ge (J := 7) (by decide)]
  decide

theorem seed_3467_aux : ∀ n ∈ Finset.Icc 9 20,
    ∃ u ∈ A5.powerset, ∑ q ∈ u, labelWeight q = n := by decide

theorem covers_A5 : Covers A5 9 20 := by
  intro n hn1 hn2
  obtain ⟨u, hu, hsum⟩ := seed_3467_aux n (Finset.mem_Icc.mpr ⟨hn1, hn2⟩)
  exact ⟨u, Finset.mem_powerset.mp hu, hsum⟩

theorem covers_A6_lo : Covers A6 9 20 := covers_mono (by decide) covers_A5

theorem covers_A6_hi : Covers A6 25 36 :=
  covers_shift_of_subset (by decide) (by decide) covers_A5
    (b := 16) ⟨{(4, 2)}, Finset.Subset.refl _, by decide⟩

theorem covers_A8_1 : Covers A8 25 36 := covers_mono (by decide) covers_A6_hi

theorem covers_A8_2 : Covers A8 36 47 :=
  covers_shift_of_subset (by decide) (by decide) covers_A6_lo
    (b := 27) ⟨{(3, 3)}, Finset.Subset.refl _, by decide⟩

theorem covers_A8_3 : Covers A8 45 56 :=
  covers_shift_of_subset (by decide) (by decide) covers_A6_lo
    (b := 36) ⟨{(6, 2)}, Finset.Subset.refl _, by decide⟩

theorem covers_A8_4 : Covers A8 52 63 :=
  covers_shift_of_subset (by decide) (by decide) covers_A6_hi
    (b := 27) ⟨{(3, 3)}, Finset.Subset.refl _, by decide⟩

theorem covers_A8_5 : Covers A8 61 72 :=
  covers_shift_of_subset (by decide) (by decide) covers_A6_hi
    (b := 36) ⟨{(6, 2)}, Finset.Subset.refl _, by decide⟩

theorem covers_A8_6 : Covers A8 72 83 :=
  covers_shift_of_subset (by decide) (by decide) covers_A6_lo
    (b := 63) ⟨{(3, 3), (6, 2)}, Finset.Subset.refl _, by decide⟩

/-- The eight labels of weight `3, 4, 6, 7, 9, 16, 27, 36` cover `[25, 83]`. -/
theorem covers_A8 : Covers A8 25 83 := by
  have m1 : Covers A8 25 47 :=
    covers_merge (Finset.Subset.refl _) (Finset.Subset.refl _) (by decide)
      covers_A8_1 covers_A8_2
  have m2 : Covers A8 25 56 :=
    covers_merge (Finset.Subset.refl _) (Finset.Subset.refl _) (by decide) m1 covers_A8_3
  have m3 : Covers A8 25 63 :=
    covers_merge (Finset.Subset.refl _) (Finset.Subset.refl _) (by decide) m2 covers_A8_4
  have m4 : Covers A8 25 72 :=
    covers_merge (Finset.Subset.refl _) (Finset.Subset.refl _) (by decide) m3 covers_A8_5
  exact covers_merge (Finset.Subset.refl _) (Finset.Subset.refl _) (by decide) m4 covers_A8_6

theorem covers_L14 : Covers L14 25 992 := by
  have h0 : Covers A8 25 83 := covers_A8
  have h1 : Covers (insert (7, 2) A8) 25 132 := covers_of_insert (by decide) h0 (by decide)
  have h2 : Covers (insert (4, 3) (insert (7, 2) A8)) 25 196 :=
    covers_of_insert (by decide) h1 (by decide)
  have h3 : Covers (insert (3, 4) (insert (4, 3) (insert (7, 2) A8))) 25 277 :=
    covers_of_insert (by decide) h2 (by decide)
  have h4 : Covers (insert (6, 3) (insert (3, 4) (insert (4, 3) (insert (7, 2) A8)))) 25 493 :=
    covers_of_insert (by decide) h3 (by decide)
  have h5 : Covers
      (insert (3, 5) (insert (6, 3) (insert (3, 4) (insert (4, 3) (insert (7, 2) A8))))) 25 736 :=
    covers_of_insert (by decide) h4 (by decide)
  have h6 : Covers
      (insert (4, 4) (insert (3, 5) (insert (6, 3) (insert (3, 4)
        (insert (4, 3) (insert (7, 2) A8)))))) 25 992 :=
    covers_of_insert (by decide) h5 (by decide)
  exact covers_mono (by decide) h6

theorem sum_labelsBelow_D3467_271 : ∑ q ∈ labelsBelow D3467 1 271, labelWeight q = 1017 := by
  rw [labelsBelow_D3467_271]
  decide

/-- The cap cover at `Y = 271` for every `D ⊇ {3, 4, 6, 7}`. -/
theorem cap_cover_3467 {D : Finset ℕ} (hsub : D3467 ⊆ D) :
    ∀ n, 25 ≤ n → n + 25 ≤ ∑ q ∈ labelsBelow D 1 271, labelWeight q →
      ∃ u ⊆ labelsBelow D 1 271, ∑ q ∈ u, labelWeight q = n := by
  refine cap_cover_transfer (k := 1) (Y := 271) (E := 25) (T := 992) hsub ?_ ?_ (by decide)
  · rw [labelsBelow_D3467_271]
    exact covers_L14
  · rw [sum_labelsBelow_D3467_271]

theorem bound_3467 : ∀ w : ℕ, 271 ≤ w →
    (w : ℚ) + 2 * (25 : ℚ) - 1 ≤
      (w : ℚ) * (∑ d ∈ D3467, (d - 1 : ℚ)⁻¹) - ∑ d ∈ D3467, (d ^ 1 : ℚ) * (d - 1 : ℚ)⁻¹ := by
  intro w hw
  rw [D3467_sigma, D3467_B]
  have : (271 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw
  linarith

/-- **Erdős 124 with cutoff `k = 1` for every `D ⊇ {3, 4, 6, 7}` with all elements `≥ 3`.** -/
theorem erdos124_of_contains_3467 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({3, 4, 6, 7} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 1 := by
  have hsub' : D3467 ⊆ D := hsub
  refine eventually_of_cap_cover (fun d hd ↦ by have := hD d hd; omega)
    ⟨3, hsub (by simp)⟩ 1 25 271 (cap_cover_3467 hsub') ?_
  exact margin_of_fixed_family hsub' (margin_of_capacity D3467_ge (by decide) bound_3467)

/-! ## The class `D ⊇ {3, 4, 5, 6}`, cutoff `k = 2` -/

/-- A duplicate-free list of labels is a valid witness for a subset sum. -/
theorem sum_labelWeight_toFinset (l : List (ℕ × ℕ)) (h : l.Nodup) :
    (∑ q ∈ l.toFinset, labelWeight q) = (l.map labelWeight).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp h
    rw [List.toFinset_cons, Finset.sum_insert (fun hm ↦ ha (List.mem_toFinset.mp hm)), ih hl]
    simp

theorem mem_labelSums_of_list {s : Finset (ℕ × ℕ)} {l : List (ℕ × ℕ)} {n : ℕ}
    (hl : ∀ q ∈ l, q ∈ s) (hnd : l.Nodup) (hsum : (l.map labelWeight).sum = n) : n ∈ labelSums s :=
  ⟨l.toFinset, fun q hq ↦ hl q (List.mem_toFinset.mp hq),
    by rw [sum_labelWeight_toFinset l hnd, hsum]⟩

/-- A finite family of small labels sits inside `labelsBelow D k w`. -/
theorem subset_labelsBelow_of_le {D : Finset ℕ} {k w w0 : ℕ} (hw : w0 ≤ w)
    (s : Finset (ℕ × ℕ)) (hs : ∀ q ∈ s, q.1 ∈ D ∧ 2 ≤ q.1 ∧ k ≤ q.2 ∧ labelWeight q < w0) :
    s ⊆ labelsBelow D k w := by
  intro q hq
  obtain ⟨h1, h2, h3, h4⟩ := hs q hq
  simp only [labelsBelow, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨⟨h1, ?_⟩, h3, ?_⟩
  · have h5 : q.2 < q.1 ^ q.2 := Nat.lt_pow_self (by omega)
    have h6 : labelWeight q = q.1 ^ q.2 := rfl
    omega
  · omega

/-- The 14 labels of `{3, 4, 5, 6}` of weight `< 1296` and exponent `≥ 2`. -/
def S14 : Finset (ℕ × ℕ) :=
  {(3, 2), (4, 2), (5, 2), (6, 2), (3, 3), (4, 3), (5, 3), (6, 3), (3, 4), (4, 4), (5, 4),
   (3, 5), (4, 5), (3, 6)}

/-- The witness for a mask: bit `i` selects the `i`-th label of `S14`. -/
def decodeK2 (m : ℕ) : List (ℕ × ℕ) :=
  (if m.testBit 0 then [(3, 2)] else []) ++ (if m.testBit 1 then [(4, 2)] else []) ++ (if m.testBit 2 then [(5, 2)] else []) ++ (if m.testBit 3 then [(6, 2)] else []) ++ (if m.testBit 4 then [(3, 3)] else []) ++ (if m.testBit 5 then [(4, 3)] else []) ++ (if m.testBit 6 then [(5, 3)] else []) ++ (if m.testBit 7 then [(6, 3)] else []) ++ (if m.testBit 8 then [(3, 4)] else []) ++ (if m.testBit 9 then [(4, 4)] else []) ++ (if m.testBit 10 then [(5, 4)] else []) ++ (if m.testBit 11 then [(3, 5)] else []) ++ (if m.testBit 12 then [(4, 5)] else []) ++ (if m.testBit 13 then [(3, 6)] else [])

/-- A script-generated table of representation masks for `[1069, 2407]`, in chunks of 96. -/
def tableK2 : List (List ℕ) :=
  [
  [4105, 8384, 8585, 10280, 3170, 3392, 8961, 4106, 10278, 10500, 8385, 10512, 10281, 8962, 1480, 3200, 4108, 8386, 4120, 4128, 10504, 8608, 8964, 4118, 3201, 4109, 8388, 4121, 1664, 10505, 3396, 3202, 4110, 8968, 4122, 4130, 4352, 1665, 8966, 1484, 3204, 8768, 3216, 4124, 4132, 4353, 4144, 10520, 10528, 3205, 8769, 3208, 4354, 1668, 1864, 3584, 3206, 8770, 3218, 4126, 4134, 4356, 4146, 4368, 1672, 8416, 8772, 3210, 8784, 1670, 4357, 3586, 4360, 1673, 8417, 8773, 3212, 4358, 3224, 3232, 4160, 4361, 3600, 3222, 8786, 3213, 4359, 4150, 4362, 4161, 8420, 3592, 1696, 8778, 3226, 3234],
  [4162, 4364, 3602, 4376, 4384, 1697, 8780, 3228, 3236, 4164, 3248, 4176, 1698, 1920, 8425, 8781, 3458, 4366, 4165, 3240, 4168, 1700, 1921, 10368, 3238, 4166, 9024, 4178, 4380, 4169, 1701, 4400, 10369, 8796, 4167, 9025, 8832, 1702, 1924, 10370, 3840, 1705, 9026, 3474, 3264, 4172, 3256, 4184, 4192, 1928, 10384, 9028, 8834, 3265, 4173, 3257, 3842, 1728, 1929, 10376, 3266, 8836, 9032, 10752, 4194, 4416, 1729, 3856, 10377, 3268, 8837, 3280, 8840, 4196, 4417, 4224, 3848, 1952, 3269, 10754, 3272, 4418, 1732, 3858, 4225, 3270, 10392, 10400, 10756, 4198, 4420, 4226, 4432, 1736, 3271, 10393],
  [10401, 8844, 1734, 10760, 4228, 4424, 6144, 10402, 10624, 3276, 4422, 3288, 3296, 4229, 4425, 4232, 10404, 10625, 10416, 4608, 4230, 9088, 6146, 3866, 4233, 1760, 1961, 10408, 4609, 3520, 4428, 6148, 4440, 6160, 1761, 4610, 10409, 9090, 3521, 3312, 4236, 1762, 6152, 4256, 4612, 3522, 4624, 6150, 11008, 6162, 1764, 6153, 4257, 4613, 3524, 4616, 4238, 9096, 6154, 4258, 4480, 10433, 4626, 3525, 4617, 8896, 9097, 6156, 4260, 4481, 6176, 4618, 10656, 11012, 6166, 11024, 4482, 4261, 6169, 3712, 4620, 8898, 4632, 4640, 4262, 4484, 6178, 6400, 3713, 4621, 8900, 4633, 4641, 9216, 4485, 6180],
  [4488, 6192, 4634, 4642, 4864, 4486, 9217, 6402, 4288, 4489, 6184, 4636, 4644, 9218, 4656, 6182, 6404, 4289, 6416, 3720, 4866, 4645, 9220, 4648, 9232, 4492, 6186, 6408, 4512, 4868, 4658, 4880, 4649, 9224, 6418, 6208, 6409, 4513, 9222, 4650, 4872, 4494, 9225, 6410, 4296, 4870, 3736, 3744, 4672, 9226, 4664, 6210, 6412, 4297, 6424, 6432, 4874, 4673, 9228, 4665, 6212, 9248, 6224, 3746, 4674, 4876, 4666, 4888, 4896, 4300, 9249, 6216, 4320, 4676, 9230, 4688, 6214, 9250, 9472, 6428, 6217, 4321, 4677, 3752, 4680, 9244, 9252, 9473, 9264, 4544, 3762, 4690, 4892, 4681, 9474, 4912],
  [6220, 9256, 4545, 6240, 4682, 9246, 9254, 9476, 4904, 9488, 9257, 6233, 3776, 4684, 3768, 4696, 4704, 9258, 9480, 6242, 6464, 3777, 4685, 9478, 4697, 4705, 9280, 9481, 6244, 4552, 6272, 4698, 4706, 4928, 9482, 9281, 6466, 3780, 4553, 6273, 4700, 4708, 9282, 4736, 6246, 6468, 6274, 6480, 3784, 4930, 4709, 9284, 4737, 9296, 4556, 6276, 6472, 6288, 4932, 4738, 4944, 4713, 9288, 6482, 6277, 6473, 6280, 9286, 4740, 4936, 6656, 6278, 11136, 6290, 4934, 6281, 3808, 4741, 9290, 4744, 6279, 6476, 6282, 6488, 4742, 4938, 6658, 9292, 4745, 9304, 9312, 6284, 3810, 6296, 6304, 6660],
  [4952, 6672, 6294, 9313, 6285, 3812, 6297, 6305, 4748, 9306, 6664, 4768, 11144, 6298, 6306, 6528, 3816, 6674, 9308, 6665, 4769, 9344, 6300, 6308, 6529, 6320, 6666, 4770, 4992, 10945, 9345, 6530, 6309, 4040, 6312, 6668, 4772, 9346, 6688, 6310, 6532, 6322, 6544, 6313, 4994, 4773, 9348, 4776, 11264, 6533, 6314, 6536, 4774, 4996, 6690, 6912, 4777, 9352, 6546, 6336, 6537, 9728, 9350, 6692, 11266, 6704, 9353, 6538, 6337, 4998, 9729, 6914, 4800, 11268, 6696, 11280, 6540, 9730, 6552, 6560, 6916, 4801, 6928, 6697, 11272, 9376, 9732, 6553, 9744, 11270, 6698, 6920, 5024, 11273, 9377, 6344],
  [6918, 9736, 6930, 6720, 5120, 9378, 9600, 6556, 9746, 5006, 9737, 6922, 4808, 5121, 9380, 9601, 11296, 9738, 5007, 6722, 5122, 4809, 9602, 6944, 6348, 9384, 9740, 6368, 6724, 5124, 6736, 5136, 11298, 11520, 9385, 9741, 6369, 4812, 5125, 6728, 5128, 11300, 9608, 11312, 6592, 5126, 9984, 5138, 6729, 5129, 9408, 9609, 11304, 6593, 5127, 9985, 5130, 5056, 11524, 9409, 11536, 11305, 9986, 6376, 6732, 5132, 9410, 5144, 5152, 11528, 9632, 9988, 5142, 10000, 5133, 9412, 5145, 5153, 11529, 9633, 6600, 5134, 9992, 5146, 5154, 5376, 9416, 9990, 6380, 10002, 9792, 9414, 5148, 5156, 5377, 5168],
  [11544, 11552, 9994, 9793, 6978, 5378, 5157, 6785, 5160, 6604, 9794, 9996, 12288, 5158, 5380, 5170, 5392, 5161, 9440, 9796, 9997, 12289, 5159, 5381, 5162, 5384, 11337, 9441, 12290, 6982, 5382, 6994, 5394, 5184, 5385, 5176, 6620, 12292, 10012, 12304, 5174, 5386, 5185, 6793, 5177, 11360, 12293, 10013, 12296, 5186, 5388, 5178, 5400, 5408, 9448, 12306, 6998, 12297, 5188, 5389, 5200, 5401, 5409, 9449, 12298, 6990, 5390, 5189, 5402, 5192, 11364, 6817, 11392, 12300, 5190, 12312, 12320, 5404, 5193, 7040, 5424, 11393, 12301, 5191, 12313, 9856, 5405, 5413, 11394, 5416, 11369, 12314, 12322, 12544, 5196, 7042],
  [5208, 5216, 5417, 11408, 12316, 12324, 12545, 12336, 7044, 5209, 5217, 6825, 11400, 12546, 9860, 10056, 11776, 5218, 5440, 7048, 5432, 12326, 12548, 12338, 12560, 9864, 5220, 5441, 5248, 5433, 9862, 12549, 11778, 12552, 5442, 5221, 6849, 5249, 12550, 11416, 11424, 12352, 12553, 5444, 5250, 5456, 5225, 7072, 12342, 12554, 12353, 5223, 11784, 5252, 5448, 7168, 11426, 12354, 12556, 5446, 12568, 12576, 5253, 5449, 5256, 11428, 12356, 11440, 5632, 5254, 10112, 7170, 6857, 5257, 12558, 12357, 11432, 5633, 5255, 5452, 7172, 5464, 7184, 7080, 5634, 12572, 12361, 9893, 12592, 5260, 5465, 7176, 5280, 5636, 9894, 5648],
  [7174, 12032, 7186, 6873, 7177, 5281, 5637, 11448, 5640, 12384, 10120, 7178, 5282, 5504, 11457, 5650, 11449, 5641, 9920, 10121, 7180, 5284, 5505, 7200, 5642, 12386, 12608, 7190, 12048, 5506, 5285, 7193, 5288, 5644, 12388, 5656, 12416, 5286, 5508, 7202, 7424, 5289, 12610, 9924, 5657, 12417, 5287, 5509, 7204, 5512, 7216, 12612, 12418, 5888, 5510, 7122, 7426, 5312, 5513, 7208, 5660, 12420, 5889, 14336, 7206, 7428, 5313, 7440, 7209, 5890, 12421, 12617, 12424, 5314, 5516, 7210, 12800, 5536, 5892, 14338, 5904, 12425, 5316, 7442, 7232, 12801, 5537, 5893, 14340, 5896, 14352, 5317, 12802, 5320, 5894, 7225],
  [5906, 5696, 5318, 14344, 12448, 12804, 5321, 12816, 7456, 5898, 5697, 5319, 14345, 7236, 12805, 7248, 12808, 5698, 5900, 14346, 12450, 12672, 5324, 12818, 7240, 5344, 5700, 5901, 5712, 12452, 12673, 14368, 12810, 7241, 5345, 5701, 5914, 5704, 12453, 14361, 11904, 12812, 5568, 12824, 12832, 12454, 12676, 14370, 14592, 7244, 5348, 5569, 7264, 12833, 11744, 12677, 14372, 12680, 14384, 12826, 12834, 13056, 5708, 11745, 14594, 12480, 12681, 14376, 7266, 7488, 13057, 12848, 14374, 14596, 12481, 14608, 11912, 13058, 5576, 7296, 12840, 12482, 5952, 14378, 14600, 12704, 13060, 12850, 7297, 12841, 12484, 5953, 5760, 14601, 7492, 7298],
  [7504, 13064, 5954, 12485, 14602, 5761, 13062, 5580, 7300, 12864, 7312, 5956, 5762, 5968, 12489, 14616, 14624, 7301, 12865, 7304, 5957, 5764, 5960, 7680, 7302, 12866, 7314, 5958, 7305, 13088, 5765, 5961, 5768, 12512, 12868, 7306, 12880, 5766, 13089, 7682, 14620, 5769, 12513, 12869, 7308, 12872, 7320, 7328, 7684, 12514, 7696, 7318, 12882, 7309, 12873, 7321, 7329, 5772, 12516, 7688, 5792, 12874, 7322, 7330, 7552, 13096, 7698, 12517, 7689, 5793, 12876, 7324, 7332, 12896, 7344, 7690, 5794, 6016, 11969, 12877, 7554, 7333, 12897, 7336, 7692, 5796, 6017, 14464, 7334, 7556, 13120, 7568, 7337, 6018, 5797, 7705],
  [14465, 12892, 12900, 13121, 12928, 5798, 6020, 14466, 7936, 5801, 13122, 7570, 7360, 12929, 7352, 6021, 14468, 6024, 14480, 13124, 12930, 7361, 6022, 7353, 7938, 5824, 6025, 14472, 7362, 12932, 13128, 14848, 7584, 7940, 5825, 7952, 14473, 7364, 12933, 7376, 12936, 5826, 6028, 14474, 7944, 6048, 7365, 14850, 7368, 12937, 5828, 7954, 7744, 7366, 14488, 14496, 14852, 7369, 14864, 5829, 7946, 5832, 7367, 14489, 14497, 12940, 5830, 14856, 12960, 7948, 5833, 14498, 14720, 7372, 14866, 7384, 7392, 7748, 7949, 7760, 14500, 14721, 14512, 14858, 12962, 13184, 5836, 7962, 7752, 5856, 6057, 14504, 14860, 7616, 13185, 14880],
  [14502, 14724, 5857, 14736, 14505, 13186, 7617, 7408, 12968, 5858, 6080, 14506, 14728, 7618, 13188, 14882, 15104, 7756, 5860, 6081, 14528, 14729, 7620, 13189, 14884, 13192, 14896, 5861, 14730, 14529, 13190, 7621, 15106, 12992, 13193, 14888, 14530, 8000, 5865, 14744, 14752, 15108, 12993, 15120, 14889, 14532, 6088, 7808, 14745, 12994, 13196, 14890, 15112, 13216, 14533, 6089, 7809, 15110, 12996, 15122, 14912, 13312, 8004, 7810, 8016, 14537, 13198, 12997, 15114, 13000, 13313, 6092, 7812, 8008, 7824, 13199, 14914, 13314, 13001, 15128, 15136, 7813, 8009, 7816, 14560, 14916, 13316, 14928, 13328, 13224, 7826]
  ]

/-- The explicit representation of every `n ∈ [1069, 2407]` as a subset sum of `S14`. -/
def reprK2 (n : ℕ) : List (ℕ × ℕ) :=
  let i := n - 1069
  decodeK2 ((tableK2.getD (i / 96) []).getD (i % 96) 0)

set_option maxRecDepth 400000 in
theorem seed_k2_aux : ∀ n ∈ Finset.Icc 1069 2407,
    (∀ q ∈ reprK2 n, q ∈ S14) ∧ (reprK2 n).Nodup ∧ ((reprK2 n).map labelWeight).sum = n := by
  decide

theorem covers_S14 : Covers S14 1069 2407 := by
  intro n hn1 hn2
  obtain ⟨h1, h2, h3⟩ := seed_k2_aux n (Finset.mem_Icc.mpr ⟨hn1, hn2⟩)
  exact mem_labelSums_of_list h1 h2 h3

/-- All 16 labels of `{3, 4, 5, 6}` below `3125`. -/
def S16 : Finset (ℕ × ℕ) := insert (3, 7) (insert (6, 4) S14)

theorem covers_S16 : Covers S16 1069 5890 := by
  have h0 : Covers S14 1069 2407 := covers_S14
  have h1 : Covers (insert (6, 4) S14) 1069 3703 := covers_of_insert (by decide) h0 (by decide)
  exact covers_of_insert (by decide) h1 (by decide)

theorem labelsBelow_D3456_k2 : labelsBelow D3456 2 3125 = S16 := by
  rw [labelsBelow_eq_range D3456_ge (J := 8) (by decide)]
  decide

theorem sum_labelsBelow_D3456_k2 : ∑ q ∈ labelsBelow D3456 2 3125, labelWeight q = 6959 := by
  rw [labelsBelow_D3456_k2]
  decide

/-- The cap cover at `Y = 3125` for every `D ⊇ {3, 4, 5, 6}`. -/
theorem cap_cover_3456_k2 {D : Finset ℕ} (hsub : D3456 ⊆ D) :
    ∀ n, 1069 ≤ n → n + 1069 ≤ ∑ q ∈ labelsBelow D 2 3125, labelWeight q →
      ∃ u ⊆ labelsBelow D 2 3125, ∑ q ∈ u, labelWeight q = n := by
  refine cap_cover_transfer (k := 2) (Y := 3125) (E := 1069) (T := 5890) hsub ?_ ?_ (by decide)
  · rw [labelsBelow_D3456_k2]
    exact covers_S16
  · rw [sum_labelsBelow_D3456_k2]

theorem D3456_B_k2 : ∑ d ∈ D3456, (d ^ 2 : ℚ) * (d - 1 : ℚ)⁻¹ = 1397 / 60 := by
  unfold D3456
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Finset.insert_eq, or_self, not_false_eq_true, and_self]
  norm_num

theorem bound_3456_k2 : ∀ w : ℕ, 7625 ≤ w →
    (w : ℚ) + 2 * (1069 : ℚ) - 1 ≤
      (w : ℚ) * (∑ d ∈ D3456, (d - 1 : ℚ)⁻¹) - ∑ d ∈ D3456, (d ^ 2 : ℚ) * (d - 1 : ℚ)⁻¹ := by
  intro w hw
  rw [D3456_sigma, D3456_B_k2]
  have : (7625 : ℚ) ≤ (w : ℚ) := by exact_mod_cast hw
  linarith

/-- The labels of weight `≤ 4096` and `≤ 6561` used for the margin below `7625`. -/
def S17 : Finset (ℕ × ℕ) := insert (4, 6) S16

def S18 : Finset (ℕ × ℕ) := insert (3, 8) S17

/-- The margin `w + 2E - 1 ≤ S₂(w)` for every `w ≥ 3125`. -/
theorem margin_3456_k2 : ∀ w, 3125 ≤ w →
    w + 2 * 1069 - 1 ≤ ∑ q ∈ labelsBelow D3456 2 w, labelWeight q := by
  intro w hw
  by_cases h1 : w ≤ 4096
  · have hs : S16 ⊆ labelsBelow D3456 2 w := subset_labelsBelow_of_le (w0 := 3125) hw S16 (by decide)
    have hsum : ∑ q ∈ S16, labelWeight q = 6959 := by decide
    have hle : ∑ q ∈ S16, labelWeight q ≤ ∑ q ∈ labelsBelow D3456 2 w, labelWeight q :=
      Finset.sum_le_sum_of_subset hs
    omega
  · by_cases h2 : w ≤ 6561
    · have hs : S17 ⊆ labelsBelow D3456 2 w :=
        subset_labelsBelow_of_le (w0 := 4097) (by omega) S17 (by decide)
      have hsum : ∑ q ∈ S17, labelWeight q = 11055 := by decide
      have hle : ∑ q ∈ S17, labelWeight q ≤ ∑ q ∈ labelsBelow D3456 2 w, labelWeight q :=
        Finset.sum_le_sum_of_subset hs
      omega
    · by_cases h3 : w ≤ 7624
      · have hs : S18 ⊆ labelsBelow D3456 2 w :=
          subset_labelsBelow_of_le (w0 := 6562) (by omega) S18 (by decide)
        have hsum : ∑ q ∈ S18, labelWeight q = 17616 := by decide
        have hle : ∑ q ∈ S18, labelWeight q ≤ ∑ q ∈ labelsBelow D3456 2 w, labelWeight q :=
          Finset.sum_le_sum_of_subset hs
        omega
      · exact margin_of_capacity D3456_ge (by decide) bound_3456_k2 w (by omega)

/-- **Erdős 124 with cutoff `k = 2` for every `D ⊇ {3, 4, 5, 6}` with all elements `≥ 3`.** -/
theorem erdos124_of_contains_3456_k2 {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d)
    (hsub : ({3, 4, 5, 6} : Finset ℕ) ⊆ D) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d 2 := by
  have hsub' : D3456 ⊆ D := hsub
  refine eventually_of_cap_cover (fun d hd ↦ by have := hD d hd; omega)
    ⟨3, hsub (by simp)⟩ 2 1069 3125 (cap_cover_3456_k2 hsub') ?_
  exact margin_of_fixed_family hsub' margin_3456_k2


end Erdos124.Paper
