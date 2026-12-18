/-
Adapted from arex1337/formal-conjectures-proofs, file Erdos124/Position.lean
(commit 3b7d581c75fd00e482deabfb20675cf3ccfaf49f), licensed under Apache-2.0.
The source proof is reused with attribution; namespace and imports were adjusted
to this project's `Erdos124.Lead` development.
-/
-- Erdős problem #124 — Target 2 support: the positioning lemma.
-- Given positive reals β i and δ i, there are arbitrarily large naturals n whose
-- log n sits just below a multiple of every β i simultaneously (fractional part of
-- log n / β i in [1 - δ i, 1)). This is the "n slightly less than a power of every
-- base" step of Tao's reconstruction of Pomerance's argument, with simultaneous
-- Dirichlet approximation (`approx_zero`) as the engine in place of Kronecker.
import Erdos124.Lead.Dirichlet

namespace Erdos124.Lead

theorem exists_nat_log_fract_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (β : ι → ℝ) (hβ : ∀ i, 0 < β i) (δ : ι → ℝ) (hδ : ∀ i, 0 < δ i) (T : ℝ) :
    ∃ n : ℕ, T < Real.log n ∧ ∀ i, 1 - δ i ≤ Int.fract (Real.log n / β i) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp T)
    have hnpos : (0 : ℝ) < n := lt_trans (Real.exp_pos T) hn
    refine ⟨n, ?_, fun i => (hι.false i).elim⟩
    rw [← Real.log_exp T]
    exact Real.log_lt_log (Real.exp_pos T) hn
  obtain ⟨i₀⟩ := hι
  haveI : Nonempty ι := ⟨i₀⟩
  -- WLOG shrink δ to δ' = min δ 1.
  set δ' : ι → ℝ := fun i => min (δ i) 1 with hδ'
  have hδ'pos : ∀ i, 0 < δ' i := fun i => lt_min (hδ i) one_pos
  have hδ'le : ∀ i, δ' i ≤ 1 := fun i => min_le_right _ _
  have hδ'min : ∀ i, δ' i ≤ δ i := fun i => min_le_left _ _
  set B : ℝ := ∑ i, β i with hB
  have hBpos : 0 < B := hB ▸ Finset.sum_pos (fun i _ => hβ i) Finset.univ_nonempty
  have hβB : ∀ i, β i ≤ B :=
    fun i => hB ▸ Finset.single_le_sum (fun j _ => (hβ j).le) (Finset.mem_univ i)
  -- ε₀ := min over i of β i * δ' i / (4B)
  set εs : Finset ℝ := Finset.univ.image (fun i => β i * δ' i / (4 * B)) with hεs
  have hεsne : εs.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
  set ε₀ : ℝ := εs.min' hεsne with hε₀
  have hε₀pos : 0 < ε₀ := by
    have hm : εs.min' hεsne ∈ εs := Finset.min'_mem _ _
    have hm2 : εs.min' hεsne ∈ Finset.univ.image (fun i => β i * δ' i / (4 * B)) := hm
    obtain ⟨j, -, hjeq⟩ := Finset.mem_image.mp hm2
    have h0 : (0 : ℝ) < β j * δ' j / (4 * B) :=
      div_pos (mul_pos (hβ j) (hδ'pos j)) (by positivity)
    exact hε₀ ▸ hjeq ▸ h0
  have hε₀le : ∀ i, ε₀ ≤ β i * δ' i / (4 * B) := by
    intro i
    show εs.min' hεsne ≤ _
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  -- w := min over i of β i * δ' i / 4
  set ws : Finset ℝ := Finset.univ.image (fun i => β i * δ' i / 4) with hws
  have hwsne : ws.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
  set w : ℝ := ws.min' hwsne with hw
  have hwpos : 0 < w := by
    have hm : ws.min' hwsne ∈ ws := Finset.min'_mem _ _
    have hm2 : ws.min' hwsne ∈ Finset.univ.image (fun i => β i * δ' i / 4) := hm
    obtain ⟨j, -, hjeq⟩ := Finset.mem_image.mp hm2
    have h0 : (0 : ℝ) < β j * δ' j / 4 := div_pos (mul_pos (hβ j) (hδ'pos j)) four_pos
    exact hw ▸ hjeq ▸ h0
  have hwle : ∀ i, w ≤ β i * δ' i / 4 := by
    intro i
    show ws.min' hwsne ≤ _
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  -- simultaneous approximation of the ratios α i = β i₀ / β i
  set α : ι → ℝ := fun i => β i₀ / β i with hα
  set X : ℝ := (max T (Real.log (2 / (Real.exp w - 1))) + 2 * w) / β i₀ with hX
  obtain ⟨m, hmM, hmk⟩ := approx_zero α hε₀pos (Nat.ceil X + 1)
  have hmX : X < (m : ℝ) := by
    have h1 : ((Nat.ceil X + 1 : ℕ) : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hmM
    have h2 : X ≤ Nat.ceil X := Nat.le_ceil X
    push_cast at h1
    linarith
  choose k hk using hmk
  set φ : ι → ℝ := fun i => (m : ℝ) * α i - (k i : ℝ) with hφ
  have hφabs : ∀ i, |φ i| < ε₀ := fun i => hk i
  -- η := max over i of β i * max (φ i) 0
  set ηs : Finset ℝ := Finset.univ.image (fun i => β i * max (φ i) 0) with hηs
  have hηsne : ηs.Nonempty := Finset.image_nonempty.mpr Finset.univ_nonempty
  set η : ℝ := ηs.max' hηsne with hη
  have hηnn : 0 ≤ η := by
    have hm : ηs.max' hηsne ∈ ηs := Finset.max'_mem _ _
    have hm2 : ηs.max' hηsne ∈ Finset.univ.image (fun i => β i * max (φ i) 0) := hm
    obtain ⟨j, -, hjeq⟩ := Finset.mem_image.mp hm2
    have h0 : (0 : ℝ) ≤ β j * max (φ j) 0 := mul_nonneg (hβ j).le (le_max_right _ _)
    exact hη ▸ hjeq ▸ h0
  have hηge : ∀ i, β i * max (φ i) 0 ≤ η := by
    intro i
    have hmem : β i * max (φ i) 0 ∈ ηs :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    show β i * max (φ i) 0 ≤ ηs.max' hηsne
    exact Finset.le_max' _ _ hmem
  have hηle : η ≤ B * ε₀ := by
    have hm : ηs.max' hηsne ∈ ηs := Finset.max'_mem _ _
    have hm2 : ηs.max' hηsne ∈ Finset.univ.image (fun i => β i * max (φ i) 0) := hm
    obtain ⟨j, -, hjeq⟩ := Finset.mem_image.mp hm2
    have h1 : β j * max (φ j) 0 ≤ B * ε₀ := by
      apply mul_le_mul (hβB j) _ (le_max_right _ _) hBpos.le
      exact max_le (le_trans (le_abs_self _) (hφabs j).le) hε₀pos.le
    exact hη ▸ hjeq ▸ h1
  have hηw : η ≤ w := by
    have h1 : ∀ i, B * ε₀ ≤ β i * δ' i / 4 := by
      intro i
      have h2 := hε₀le i
      have h3 : B * (β i * δ' i / (4 * B)) = β i * δ' i / 4 := by
        field_simp [hBpos.ne']
      calc B * ε₀ ≤ B * (β i * δ' i / (4 * B)) := mul_le_mul_of_nonneg_left h2 hBpos.le
        _ = β i * δ' i / 4 := h3
    have h4 : ∀ y ∈ ws, B * ε₀ ≤ y := by
      intro y hy
      have hy2 : y ∈ Finset.univ.image (fun i => β i * δ' i / 4) := hy
      obtain ⟨i, -, hiy⟩ := Finset.mem_image.mp hy2
      exact hiy ▸ h1 i
    rw [hw]
    exact le_trans hηle (Finset.le_min' _ _ _ h4)
  -- L := m * β i₀ − η, and the gap fact
  set L : ℝ := (m : ℝ) * β i₀ - η with hL
  have hXβ : X * β i₀ = max T (Real.log (2 / (Real.exp w - 1))) + 2 * w := by
    rw [hX]
    exact div_mul_cancel₀ _ (hβ i₀).ne'
  have hmβ : max T (Real.log (2 / (Real.exp w - 1))) + 2 * w < (m : ℝ) * β i₀ :=
    hXβ ▸ mul_lt_mul_of_pos_right hmX (hβ i₀)
  have hLwT : T < L - w := by
    rw [hL]
    linarith [hmβ, hηw, le_max_left T (Real.log (2 / (Real.exp w - 1)))]
  have hLwl : Real.log (2 / (Real.exp w - 1)) < L - w := by
    rw [hL]
    linarith [hmβ, hηw, le_max_right T (Real.log (2 / (Real.exp w - 1)))]
  have hw1 : (1 : ℝ) < Real.exp w := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr hwpos
  have hwp : (0 : ℝ) < Real.exp w - 1 := sub_pos.mpr hw1
  have h2pos : (0 : ℝ) < 2 / (Real.exp w - 1) := div_pos two_pos hwp
  have hgap : 2 < Real.exp L - Real.exp (L - w) := by
    have e1 : Real.exp (L - w) * (Real.exp w - 1) = Real.exp L - Real.exp (L - w) := by
      rw [mul_sub, ← Real.exp_add (L - w) w, sub_add_cancel, mul_one]
    have e2 : 2 / (Real.exp w - 1) < Real.exp (L - w) := by
      have h := Real.exp_lt_exp.mpr hLwl
      rwa [Real.exp_log h2pos] at h
    have e3 := mul_lt_mul_of_pos_right e2 hwp
    rw [div_mul_cancel₀ _ hwp.ne'] at e3
    rw [← e1]
    exact e3
  -- the integer candidate(s)
  set A : ℝ := Real.exp (L - w) with hA
  set c : ℝ := Real.exp L with hc
  have hApos : 0 < A := Real.exp_pos _
  have hcgt : A + 2 < c := by
    rw [hA, hc]
    linarith [hgap]
  -- key: any natural strictly between A and c works
  have key : ∀ n : ℕ, A < (n : ℝ) → (n : ℝ) < c →
      ∀ i, 1 - δ i ≤ Int.fract (Real.log n / β i) := by
    intro n hnA hnc i
    have hnpos : (0 : ℝ) < n := lt_trans hApos hnA
    have hlog1 : L - w < Real.log n := by
      have h := Real.log_lt_log hApos hnA
      rwa [hA, Real.log_exp] at h
    have hlog2 : Real.log n < L := by
      have h := Real.log_lt_log hnpos hnc
      rwa [hc, Real.log_exp] at h
    set u : ℝ := L - Real.log n with hu
    have hu0 : 0 < u := sub_pos.mpr hlog2
    have huw : u < w := by
      rw [hu]
      linarith [hlog1]
    set x : ℝ := Real.log n / β i with hx
    have hαi : α i = β i₀ / β i := rfl
    have hφi : φ i = (m : ℝ) * α i - (k i : ℝ) := rfl
    have hxeq : x = (k i : ℝ) + φ i - (η + u) / β i := by
      have hlogeq : Real.log n = (m : ℝ) * β i₀ - η - u := by
        rw [hu, hL]
        ring
      rw [hx, hlogeq, hφi, hαi]
      field_simp [(hβ i).ne']
      ring
    have hηu : η + u < β i * δ' i / 2 := by
      have e1 : η ≤ β i * δ' i / 4 := le_trans hηw (hwle i)
      have e2 : u < β i * δ' i / 4 := lt_of_lt_of_le huw (hwle i)
      have e3 : β i * δ' i / 4 + β i * δ' i / 4 = β i * δ' i / 2 := by ring
      linarith [e1, e2, e3]
    have hdiv : (η + u) / β i ≤ δ' i / 2 := by
      rw [div_le_iff₀ (hβ i)]
      have e4 : β i * δ' i / 2 = δ' i / 2 * β i := by ring
      linarith [hηu, e4]
    have hφbounds := abs_lt.mp (hφabs i)
    have hεquarter : ε₀ ≤ 1 / 4 := by
      have e := hε₀le i₀
      have e2 : β i₀ * δ' i₀ / (4 * B) ≤ B * 1 / (4 * B) :=
        div_le_div_of_nonneg_right
          (mul_le_mul (hβB i₀) (hδ'le i₀) (hδ'pos i₀).le hBpos.le) (by positivity)
      have e3 : B * 1 / (4 * B) = 1 / 4 := by
        field_simp [hBpos.ne']
      linarith [e, e2, e3]
    have hεδ : ε₀ ≤ δ i / 4 := by
      have e := hε₀le i
      have e2 : β i * δ' i / (4 * B) = β i / B * (δ' i / 4) := by
        field_simp [hBpos.ne']
      have e3 : β i / B ≤ 1 := by
        rw [div_le_one hBpos]
        exact hβB i
      have e4 : β i / B * (δ' i / 4) ≤ 1 * (δ' i / 4) := by
        apply mul_le_mul_of_nonneg_right e3
        exact div_nonneg (hδ'pos i).le four_pos.le
      have e5 : δ' i / 4 ≤ δ i / 4 :=
        div_le_div_of_nonneg_right (hδ'min i) (by norm_num)
      linarith [e, e2, e4, e5]
    have hfloor : ⌊x⌋ = k i - 1 := by
      rw [Int.floor_eq_iff]
      have hcast : ((k i - 1 : ℤ) : ℝ) = (k i : ℝ) - 1 := by norm_cast
      rw [hcast, hxeq]
      constructor
      · -- k − 1 ≤ k + φ − (η+u)/β
        have hεhalf : ε₀ ≤ 1 / 2 := le_trans hεquarter (by norm_num)
        have hδ'half : δ' i / 2 ≤ 1 / 2 := by
          have := hδ'le i
          linarith
        have hφlo : -ε₀ < φ i := hφbounds.1
        have : (η + u) / β i ≤ 1 / 2 := le_trans hdiv hδ'half
        linarith [hφlo, this, hεhalf]
      · -- k + φ − (η+u)/β < k
        rcases lt_or_ge (φ i) 0 with hφi | hφi
        · have hpos : (0 : ℝ) < (η + u) / β i := by
            apply div_pos _ (hβ i)
            exact lt_of_lt_of_le hu0 (le_add_of_nonneg_left hηnn)
          linarith [hφi, hpos]
        · have e1 : β i * φ i ≤ η := by
            have h := hηge i
            rwa [max_eq_left hφi] at h
          have e2 : φ i < (η + u) / β i := by
            rw [lt_div_iff₀ (hβ i)]
            have e5 : φ i * β i ≤ η := by
              rw [mul_comm]
              exact e1
            linarith [hu0, e5]
          linarith [e2]
    have hfract : Int.fract x = 1 + φ i - (η + u) / β i := by
      rw [← Int.self_sub_floor x, hfloor, hxeq]
      push_cast
      ring
    have hgoal : (1 : ℝ) - δ i ≤ Int.fract x := by
      rw [hfract]
      have hφlo : -ε₀ < φ i := hφbounds.1
      have hδ'δ : δ' i ≤ δ i := hδ'min i
      linarith [hφlo, hdiv, hεδ, hδ'δ]
    rwa [hx] at hgoal
  -- pick the integer
  by_cases hcint : (⌊c⌋₊ : ℝ) = c
  · have h2c : (2 : ℝ) ≤ c := by linarith [hcgt, hApos]
    have hc2 : 2 ≤ ⌊c⌋₊ := Nat.le_floor (by exact_mod_cast h2c)
    have hc0 : 0 < ⌊c⌋₊ := lt_of_lt_of_le two_pos hc2
    refine ⟨⌊c⌋₊ - 1, ?_, key (⌊c⌋₊ - 1) ?_ ?_⟩
    · have hnc : ((⌊c⌋₊ - 1 : ℕ) : ℝ) = c - 1 := by
        rw [Nat.cast_pred hc0, hcint]
      have hnA : A < ((⌊c⌋₊ - 1 : ℕ) : ℝ) := by
        rw [hnc]
        linarith [hcgt]
      have hloglt : Real.log A < Real.log (⌊c⌋₊ - 1 : ℕ) :=
        Real.log_lt_log hApos hnA
      rw [hA, Real.log_exp] at hloglt
      linarith [hLwT, hloglt]
    · rw [Nat.cast_pred hc0, hcint]
      linarith [hcgt]
    · rw [Nat.cast_pred hc0, hcint]
      have : (0 : ℝ) < c := lt_trans hApos (by linarith [hcgt] : A < c)
      linarith
  · refine ⟨⌊c⌋₊, ?_, key ⌊c⌋₊ ?_ ?_⟩
    · have hnA : A < (⌊c⌋₊ : ℝ) := by
        have h := Nat.lt_floor_add_one c
        linarith [hcgt]
      have hloglt : Real.log A < Real.log (⌊c⌋₊ : ℕ) := Real.log_lt_log hApos hnA
      rw [hA, Real.log_exp] at hloglt
      linarith [hLwT, hloglt]
    · have h := Nat.lt_floor_add_one c
      linarith [hcgt]
    · exact lt_of_le_of_ne (Nat.floor_le (Real.exp_pos _).le) hcint

end Erdos124.Lead
