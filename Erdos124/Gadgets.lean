import Erdos124.Defs
import Erdos124.Propagation

open Filter
open scoped Pointwise

namespace Erdos124

/-!
# Difference-one gadgets (Graham's scheme)

The cap-cover property of `Erdos124/Propagation.lean` — the subset sums of the labels below `Y`
contain a long interval — is equivalent, by Graham's scheme, to two much more concrete
statements:

1. there is a finite family of **difference-one gadgets**, i.e. pairs `(U, V)` of disjoint label
   sets with `∑ U = ∑ V + 1`;
2. deleting the gadget labels from the cap does not destroy the **gap bound**: every remaining
   label has weight at most the total weight of the strictly smaller remaining labels plus the
   number of gadgets.

Indeed a family of `m` gadgets provides all offsets `0, 1, …, m` on top of the fixed baseline
`W = ∑ V` (`gadget_offsets`), so a set whose subset sums have gaps `≤ m` becomes a set whose
subset sums contain the interval `[W, W + C]` (`cover_of_gadgets`), and the cap-cover property
follows with edge `E = W + m` (`cap_cover_of_gadgets`, `cap_cover_of_gadget_cover`).

`erdos124_ne_zero_of_gadgets` is the resulting reduction: for `σ > 1` the main statement follows
from `GadgetCover D k`.  For the power-block family the gadgets come from Euler's theorem
(`c ^ e ≡ 1 mod h ^ K`) and the signed completeness of a block with `2 σ(C) ≥ 1`; that case is
`erdos124_ne_zero_of_power_block` in `Erdos124.lean`.
-/

/-- Gap form of Brown's lemma: if every coin of `s` has weight at most the total weight of the
strictly smaller coins plus `G`, then every `n ≤ ∑ s` is within `G` above a subset sum. -/
theorem subsetSums_gaps {ι : Type*} [DecidableEq ι] (w : ι → ℕ) (s : Finset ι) (G : ℕ)
    (hgap : ∀ p ∈ s, w p ≤ (∑ q ∈ s.filter (fun q ↦ w q < w p), w q) + G) :
    ∀ n ≤ ∑ q ∈ s, w q, ∃ u ⊆ s, n - G ≤ ∑ q ∈ u, w q ∧ ∑ q ∈ u, w q ≤ n := by
  refine Finset.strongInductionOn
    (p := fun s ↦ (∀ p ∈ s, w p ≤ (∑ q ∈ s.filter (fun q ↦ w q < w p), w q) + G) →
      ∀ n ≤ ∑ q ∈ s, w q, ∃ u ⊆ s, n - G ≤ ∑ q ∈ u, w q ∧ ∑ q ∈ u, w q ≤ n) s ?_ hgap
  intro s ih hgap n hn
  by_cases hs : s = ∅
  · subst hs
    simp only [Finset.sum_empty] at hn
    have hn0 : n = 0 := by omega
    subst hn0
    exact ⟨∅, Finset.empty_subset _, by simp, by simp⟩
  · obtain ⟨p, hp, hpmax⟩ := Finset.exists_max_image s w (Finset.ne_empty_iff_nonempty.mp hs)
    set t := s.erase p
    have htsub : t ⊂ s := Finset.erase_ssubset hp
    have hsum : ∑ q ∈ s, w q = ∑ q ∈ t, w q + w p := by
      rw [← Finset.add_sum_erase s w hp, add_comm]
    have hgapt : ∀ q ∈ t, w q ≤ (∑ r ∈ t.filter (fun r ↦ w r < w q), w r) + G := by
      intro q hq
      have hq' : q ∈ s := Finset.mem_of_mem_erase hq
      have hfilt : s.filter (fun r ↦ w r < w q) = t.filter (fun r ↦ w r < w q) := by
        ext r
        simp only [Finset.mem_filter, t, Finset.mem_erase]
        constructor
        · rintro ⟨hrs, hrq⟩
          refine ⟨⟨?_, hrs⟩, hrq⟩
          rintro rfl
          have := hpmax q hq'
          omega
        · rintro ⟨⟨_, hrs⟩, hrq⟩
          exact ⟨hrs, hrq⟩
      have h1 := hgap q hq'
      rwa [hfilt] at h1
    have iht := ih t htsub hgapt
    by_cases hn' : n ≤ ∑ q ∈ t, w q
    · obtain ⟨u, hut, hu1, hu2⟩ := iht n hn'
      exact ⟨u, hut.trans (Finset.erase_subset p s), hu1, hu2⟩
    · by_cases hnW : w p ≤ n
      · have hn'' : n - w p ≤ ∑ q ∈ t, w q := by omega
        obtain ⟨u, hut, hu1, hu2⟩ := iht (n - w p) hn''
        refine ⟨insert p u, ?_, ?_, ?_⟩
        · intro r hr
          rcases Finset.mem_insert.mp hr with rfl | hr
          · exact hp
          · exact Finset.mem_of_mem_erase (hut hr)
        · rw [Finset.sum_insert (fun h ↦ Finset.notMem_erase p s (hut h))]
          omega
        · rw [Finset.sum_insert (fun h ↦ Finset.notMem_erase p s (hut h))]
          omega
      · refine ⟨t, Finset.erase_subset p s, ?_, ?_⟩
        · have h1 := hgap p hp
          have h2 : ∑ r ∈ s.filter (fun r ↦ w r < w p), w r ≤ ∑ q ∈ t, w q := by
            refine Finset.sum_le_sum_of_subset fun r hr ↦ ?_
            simp only [Finset.mem_filter] at hr
            refine Finset.mem_erase.mpr ⟨?_, hr.1⟩
            rintro rfl
            simp at hr
          omega
        · omega

/-! ### Gadgets -/

/-- A difference-one gadget: two disjoint coin sets `U`, `V` with `∑ U = ∑ V + 1`. -/
def IsGadget {ι : Type*} [DecidableEq ι] (w : ι → ℕ) (U V : Finset ι) : Prop :=
  Disjoint U V ∧ ∑ p ∈ U, w p = ∑ p ∈ V, w p + 1

/-- A family of difference-one gadgets whose supports are pairwise disjoint. -/
def IsGadgetFamily {ι : Type*} [DecidableEq ι] (w : ι → ℕ)
    (G : Finset (Finset ι × Finset ι)) : Prop :=
  (∀ g ∈ G, IsGadget w g.1 g.2) ∧
    ∀ g ∈ G, ∀ g' ∈ G, g ≠ g' → Disjoint (g.1 ∪ g.2) (g'.1 ∪ g'.2)

/-- The coins used by a gadget family. -/
def gadgetUnion {ι : Type*} [DecidableEq ι] (G : Finset (Finset ι × Finset ι)) : Finset ι :=
  G.biUnion (fun g ↦ g.1 ∪ g.2)

/-- The total weight of the `V`-halves: the baseline of the gadget offsets. -/
def gadgetBase {ι : Type*} [DecidableEq ι] (w : ι → ℕ)
    (G : Finset (Finset ι × Finset ι)) : ℕ :=
  ∑ g ∈ G, ∑ p ∈ g.2, w p

/-- `m` gadgets give all offsets `0, …, m` above the baseline `∑ V`: for every `t ≤ |G|` the
subset sums of the gadget coins contain `W + t`. -/
theorem gadget_offsets {ι : Type*} [DecidableEq ι] (w : ι → ℕ)
    (G : Finset (Finset ι × Finset ι)) (hG : IsGadgetFamily w G) :
    ∀ t ≤ G.card, ∃ u ⊆ gadgetUnion G, ∑ p ∈ u, w p = gadgetBase w G + t := by
  intro t ht
  obtain ⟨J, hJG, hJcard⟩ := Finset.exists_subset_card_eq ht
  set u := J.biUnion (fun g ↦ g.1) ∪ (G \ J).biUnion (fun g ↦ g.2)
  have hdisjU : (J : Set (Finset ι × Finset ι)).PairwiseDisjoint (fun g ↦ g.1) := by
    intro g hg g' hg' hne
    exact (hG.2 g (hJG hg) g' (hJG hg') hne).mono Finset.subset_union_left Finset.subset_union_left
  have hdisjV : ((G \ J : Finset (Finset ι × Finset ι)) : Set (Finset ι × Finset ι)).PairwiseDisjoint
      (fun g : Finset ι × Finset ι ↦ g.2) := by
    intro g hg g' hg' hne
    exact (hG.2 g (Finset.mem_sdiff.mp hg).1 g' (Finset.mem_sdiff.mp hg').1 hne).mono
      Finset.subset_union_right Finset.subset_union_right
  have hdisjUV : Disjoint (J.biUnion (fun g ↦ g.1)) ((G \ J).biUnion (fun g ↦ g.2)) := by
    rw [Finset.disjoint_biUnion_left]
    intro g hg
    rw [Finset.disjoint_biUnion_right]
    intro g' hg'
    have hne : g ≠ g' := fun h ↦ (Finset.mem_sdiff.mp hg').2 (h ▸ hg)
    exact (hG.2 g (hJG hg) g' (Finset.mem_sdiff.mp hg').1 hne).mono
      Finset.subset_union_left Finset.subset_union_right
  refine ⟨u, ?_, ?_⟩
  · intro p hp
    simp only [u, Finset.mem_union, Finset.mem_biUnion] at hp
    simp only [gadgetUnion, Finset.mem_biUnion]
    rcases hp with ⟨g, hg, hp⟩ | ⟨g, hg, hp⟩
    · exact ⟨g, hJG hg, Finset.mem_union_left _ hp⟩
    · exact ⟨g, (Finset.mem_sdiff.mp hg).1, Finset.mem_union_right _ hp⟩
  · rw [Finset.sum_union hdisjUV, Finset.sum_biUnion hdisjU, Finset.sum_biUnion hdisjV]
    have h1 : ∑ g ∈ J, ∑ p ∈ g.1, w p = ∑ g ∈ J, ∑ p ∈ g.2, w p + J.card := by
      calc ∑ g ∈ J, ∑ p ∈ g.1, w p
          = ∑ g ∈ J, (∑ p ∈ g.2, w p + 1) :=
            Finset.sum_congr rfl fun g hg ↦ (hG.1 g (hJG hg)).2
        _ = ∑ g ∈ J, ∑ p ∈ g.2, w p + J.card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
    have h2 : ∑ g ∈ J, ∑ p ∈ g.2, w p + ∑ g ∈ G \ J, ∑ p ∈ g.2, w p = gadgetBase w G := by
      simp only [gadgetBase]
      have h := Finset.sum_sdiff hJG (f := fun g ↦ ∑ p ∈ g.2, w p)
      omega
    omega

/-- Graham's assembly: if the subset sums of `s` have gaps `≤ |G|` and `G` is a family of
difference-one gadgets disjoint from `s`, then the subset sums of `s ∪ G` contain the interval
`[W, W + ∑ s]`, where `W` is the gadget baseline. -/
theorem cover_of_gadgets {ι : Type*} [DecidableEq ι] (w : ι → ℕ) (s : Finset ι)
    (G : Finset (Finset ι × Finset ι)) (hG : IsGadgetFamily w G)
    (hdisj : Disjoint s (gadgetUnion G))
    (hgap : ∀ p ∈ s, w p ≤ (∑ q ∈ s.filter (fun q ↦ w q < w p), w q) + G.card) :
    ∀ n, gadgetBase w G ≤ n → n ≤ gadgetBase w G + ∑ q ∈ s, w q →
      ∃ u ⊆ s ∪ gadgetUnion G, ∑ p ∈ u, w p = n := by
  intro n hn1 hn2
  obtain ⟨u₀, hu₀, hu₀1, hu₀2⟩ := subsetSums_gaps w s G.card hgap (n - gadgetBase w G) (by omega)
  obtain ⟨u₁, hu₁, hu₁sum⟩ := gadget_offsets w G hG
    (n - gadgetBase w G - ∑ q ∈ u₀, w q) (by omega)
  refine ⟨u₀ ∪ u₁, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact Finset.mem_union_left _ (hu₀ hp)
    · exact Finset.mem_union_right _ (hu₁ hp)
  · rw [Finset.sum_union ((hdisj.mono_left hu₀).mono_right hu₁)]
    omega

/-- The cap-cover form: if `L = s ∪ G` where `s` has gaps `≤ |G|` and `G` is a family of
difference-one gadgets, then the subset sums of `L` contain `[E, ∑ L − E]` with
`E = W + |G|`, `W` the gadget baseline. -/
theorem cap_cover_of_gadgets {ι : Type*} [DecidableEq ι] (w : ι → ℕ) (L s : Finset ι)
    (G : Finset (Finset ι × Finset ι)) (hG : IsGadgetFamily w G)
    (hL : L = s ∪ gadgetUnion G) (hdisj : Disjoint s (gadgetUnion G))
    (hgap : ∀ p ∈ s, w p ≤ (∑ q ∈ s.filter (fun q ↦ w q < w p), w q) + G.card) :
    ∀ n, gadgetBase w G + G.card ≤ n → n + (gadgetBase w G + G.card) ≤ ∑ q ∈ L, w q →
      ∃ u ⊆ L, ∑ q ∈ u, w q = n := by
  intro n hn1 hn2
  have hcap : ∑ q ∈ L, w q = ∑ q ∈ s, w q + (2 * gadgetBase w G + G.card) := by
    rw [hL, Finset.sum_union hdisj]
    congr 1
    have hdisj' : (G : Set (Finset ι × Finset ι)).PairwiseDisjoint (fun g ↦ g.1 ∪ g.2) :=
      fun g hg g' hg' hne ↦ hG.2 g hg g' hg' hne
    simp only [gadgetUnion]
    rw [Finset.sum_biUnion hdisj']
    calc ∑ g ∈ G, ∑ p ∈ g.1 ∪ g.2, w p
        = ∑ g ∈ G, (2 * ∑ p ∈ g.2, w p + 1) := by
            refine Finset.sum_congr rfl fun g hg ↦ ?_
            have hg' := hG.1 g hg
            rw [Finset.sum_union hg'.1, hg'.2]
            omega
      _ = 2 * (∑ g ∈ G, ∑ p ∈ g.2, w p) + G.card := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_one]
      _ = 2 * gadgetBase w G + G.card := rfl
  obtain ⟨u, hu, husum⟩ := cover_of_gadgets w s G hG hdisj hgap n (by omega) (by omega)
  exact ⟨u, by rwa [hL], husum⟩

/-! ### The reduction -/

theorem labelsBelow_mono {D : Finset ℕ} {k M N : ℕ} (h : M ≤ N) :
    labelsBelow D k M ⊆ labelsBelow D k N := by
  intro p hp
  have hp' := mem_labelsBelow hp
  have h2 : p.2 < M + 1 := by
    unfold labelsBelow at hp
    exact Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
  rw [labelsBelow, Finset.mem_filter, Finset.mem_product]
  refine ⟨⟨hp'.1, ?_⟩, hp'.2.1, ?_⟩
  · rw [Finset.mem_range]; omega
  · omega

/-- Graham's scheme as a hypothesis on the labels of `D` with cutoff `k`: a fixed finite family of
difference-one gadgets, and for every large `Y` the cap labels outside the gadgets have subset
sums with gaps at most the number of gadgets. -/
def GadgetCover (D : Finset ℕ) (k : ℕ) : Prop :=
  ∃ G : Finset (Finset (ℕ × ℕ) × Finset (ℕ × ℕ)),
    IsGadgetFamily labelWeight G ∧
    (∃ Y₀ : ℕ, ∀ p ∈ gadgetUnion G, p ∈ labelsBelow D k Y₀) ∧
    ∀ᶠ Y in atTop, ∀ p ∈ (labelsBelow D k Y).filter (fun p ↦ p ∉ gadgetUnion G),
      labelWeight p ≤
        (∑ q ∈ (labelsBelow D k Y).filter
          (fun q ↦ q ∉ gadgetUnion G ∧ labelWeight q < labelWeight p), labelWeight q) + G.card

/-- `GadgetCover` implies the cap-cover half of `CapCover`, with edge
`E = W + |G|`, `W` the gadget baseline. -/
theorem cap_cover_of_gadget_cover {D : Finset ℕ} {k : ℕ} (h : GadgetCover D k) :
    ∃ E : ℕ, ∀ᶠ Y in atTop, ∀ n, E ≤ n → n + E ≤ ∑ q ∈ labelsBelow D k Y, labelWeight q →
      ∃ u ⊆ labelsBelow D k Y, ∑ q ∈ u, labelWeight q = n := by
  obtain ⟨G, hG, ⟨Y₀, hY₀⟩, hgap⟩ := h
  refine ⟨gadgetBase labelWeight G + G.card, ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hgap
  refine Filter.eventually_atTop.mpr ⟨max N Y₀, fun Y hY ↦ ?_⟩
  have hNY : N ≤ Y := le_trans (le_max_left _ _) hY
  have hY₀Y : Y₀ ≤ Y := le_trans (le_max_right _ _) hY
  have hsubG : gadgetUnion G ⊆ labelsBelow D k Y :=
    fun p hp ↦ labelsBelow_mono hY₀Y (hY₀ p hp)
  set s := (labelsBelow D k Y).filter (fun p ↦ p ∉ gadgetUnion G)
  have hL : labelsBelow D k Y = s ∪ gadgetUnion G := by
    ext p
    simp only [s, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hp
      by_cases hpU : p ∈ gadgetUnion G
      · exact Or.inr hpU
      · exact Or.inl ⟨hp, hpU⟩
    · rintro (⟨hp, _⟩ | hpU)
      · exact hp
      · exact hsubG hpU
  have hdisj : Disjoint s (gadgetUnion G) := by
    refine Finset.disjoint_left.mpr fun p hp hpU ↦ ?_
    exact (Finset.mem_filter.mp hp).2 hpU
  have hgap' : ∀ p ∈ s, labelWeight p ≤
      (∑ q ∈ s.filter (fun q ↦ labelWeight q < labelWeight p), labelWeight q) + G.card := by
    intro p hp
    have h1 := hN Y hNY p hp
    have hfilt : s.filter (fun q ↦ labelWeight q < labelWeight p) =
        (labelsBelow D k Y).filter
          (fun q ↦ q ∉ gadgetUnion G ∧ labelWeight q < labelWeight p) := by
      ext q
      simp only [s, Finset.mem_filter]
      exact and_assoc
    rw [hfilt]
    exact h1
  exact cap_cover_of_gadgets labelWeight (labelsBelow D k Y) s G hG hL hdisj hgap'

/-- Graham's scheme: for `σ > 1` the main statement follows from `GadgetCover`. -/
theorem erdos124_ne_zero_of_gadgets
    (hcore : ∀ k ≠ 0, ∀ D : Finset ℕ, (∀ d ∈ D, 3 ≤ d) → 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹ →
      D.gcd id = 1 → GadgetCover D k) :
    ∀ k ≠ 0, ∀ D : Finset ℕ, (∀ d ∈ D, 3 ≤ d) → 1 < ∑ d ∈ D, (d - 1 : ℚ)⁻¹ → D.gcd id = 1 →
      ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k := by
  intro k hk D hD hσ hgcd
  obtain ⟨E, hE⟩ := cap_cover_of_gadget_cover (hcore k hk D hD hσ hgcd)
  have hDne : D.Nonempty := by
    rcases Finset.eq_empty_or_nonempty D with rfl | h
    · norm_num at hσ
    · exact h
  exact eventually_of_cap_cover_sigma_gt_one (fun d hd ↦ by have := hD d hd; omega) hDne k E hσ hE

end Erdos124
