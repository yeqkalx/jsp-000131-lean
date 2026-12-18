/-
Adapted from arex1337/formal-conjectures-proofs, file Erdos124/Dirichlet.lean
(commit 3b7d581c75fd00e482deabfb20675cf3ccfaf49f), licensed under Apache-2.0.
The source proof is reused with attribution; namespace and imports were adjusted
to this project's `Erdos124.Lead` development.
-/
-- Erdős problem #124 — Target 2 support: simultaneous Diophantine approximation.
-- Mathlib v4.32.2 has only 1-dimensional Dirichlet
-- (`Mathlib/NumberTheory/DiophantineApproximation/Basic.lean`); the simultaneous
-- box-principle version below is proved in-project (this file is the "Mathlib gap"
-- lift identified in the attack brief).
import Mathlib

namespace Erdos124.Lead

/-- If `a b ∈ [0, 1)` have equal natural floors after scaling by `N`, they differ
by less than `1/N`. -/
theorem abs_sub_lt_one_div_of_floor_mul_eq {a b : ℝ} {N : ℕ} (hN : 0 < N)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (h : ⌊a * N⌋₊ = ⌊b * N⌋₊) : |a - b| < 1 / N := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hab1 : a * N < b * N + 1 := by
    have e := Nat.lt_floor_add_one (a * N)
    rw [h] at e
    have e2 := Nat.floor_le (mul_nonneg hb0 hNr.le)
    linarith
  have hab2 : b * N < a * N + 1 := by
    have e := Nat.lt_floor_add_one (b * N)
    rw [← h] at e
    have e2 := Nat.floor_le (mul_nonneg ha0 hNr.le)
    linarith
  have habs : |a * N - b * N| < 1 := by
    rw [abs_sub_lt_iff]
    constructor <;> linarith
  have hfactor : a * N - b * N = (a - b) * N := (sub_mul a b N).symm
  rw [hfactor, abs_mul, abs_of_pos hNr] at habs
  rw [lt_div_iff₀ hNr]
  exact habs

/-- **Simultaneous Dirichlet approximation.** For any reals `α i` and any `N ≥ 1`,
some positive integer `m ≤ N ^ card ι` makes every `m * α i` within `1/N` of an
integer. Classical box principle on the `ι`-dimensional torus. -/
theorem simultaneous_dirichlet {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → ℝ)
    {N : ℕ} (hN : 0 < N) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ N ^ Fintype.card ι ∧
      ∀ i, ∃ k : ℤ, |(m : ℝ) * α i - k| < 1 / N := by
  classical
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hbox : ∀ j : Fin (N ^ Fintype.card ι + 1), ∀ i : ι,
      ⌊Int.fract ((j : ℕ) * α i) * N⌋₊ < N := by
    intro j i
    have h0 : (0 : ℝ) ≤ Int.fract ((j : ℕ) * α i) * (N : ℝ) :=
      mul_nonneg (Int.fract_nonneg _) hNr.le
    rw [Nat.floor_lt h0]
    calc Int.fract ((j : ℕ) * α i) * (N : ℝ)
        < 1 * (N : ℝ) := mul_lt_mul_of_pos_right (Int.fract_lt_one _) hNr
      _ = (N : ℝ) := one_mul _
  let b : Fin (N ^ Fintype.card ι + 1) → ι → Fin N :=
    fun j i => ⟨⌊Int.fract ((j : ℕ) * α i) * N⌋₊, hbox j i⟩
  have hcard : Fintype.card (ι → Fin N) < Fintype.card (Fin (N ^ Fintype.card ι + 1)) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact Nat.lt_succ_self _
  obtain ⟨j, j', hne, hbb⟩ := Fintype.exists_ne_map_eq_of_card_lt b hcard
  obtain ⟨j₁, j₂, h12, hbb12⟩ :
      ∃ j₁ j₂ : Fin (N ^ Fintype.card ι + 1), j₁ < j₂ ∧ b j₁ = b j₂ := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨j, j', h, hbb⟩
    · exact ⟨j', j, h, hbb.symm⟩
  have h12v : (j₁ : ℕ) < (j₂ : ℕ) := Fin.lt_def.mp h12
  refine ⟨(j₂ : ℕ) - (j₁ : ℕ), by omega,
    le_trans (Nat.sub_le _ _) (Nat.le_of_lt_succ j₂.isLt), ?_⟩
  intro i
  have hfloor : ⌊Int.fract ((j₁ : ℕ) * α i) * N⌋₊ = ⌊Int.fract ((j₂ : ℕ) * α i) * N⌋₊ :=
    congrArg Fin.val (congrFun hbb12 i)
  refine ⟨⌊((j₂ : ℕ) : ℝ) * α i⌋ - ⌊((j₁ : ℕ) : ℝ) * α i⌋, ?_⟩
  have hmc : (((j₂ : ℕ) - (j₁ : ℕ) : ℕ) : ℝ) = ((j₂ : ℕ) : ℝ) - ((j₁ : ℕ) : ℝ) :=
    Nat.cast_sub h12v.le
  have key : (((j₂ : ℕ) - (j₁ : ℕ) : ℕ) : ℝ) * α i
        - ((⌊((j₂ : ℕ) : ℝ) * α i⌋ - ⌊((j₁ : ℕ) : ℝ) * α i⌋ : ℤ) : ℝ)
      = Int.fract (((j₂ : ℕ) : ℝ) * α i) - Int.fract (((j₁ : ℕ) : ℝ) * α i) := by
    rw [hmc, Int.cast_sub, sub_mul, ← Int.self_sub_floor (((j₂ : ℕ) : ℝ) * α i),
      ← Int.self_sub_floor (((j₁ : ℕ) : ℝ) * α i)]
    ring
  rw [key]
  exact abs_sub_lt_one_div_of_floor_mul_eq hN (Int.fract_nonneg _) (Int.fract_nonneg _)
    hfloor.symm

/-- **Arbitrarily large simultaneous approximations.** For every `ε > 0` there are
arbitrarily large `m` with every `m * α i` within `ε` of an integer. (If some
`m₀ ≥ 1` makes all `m₀ * α i` integral, multiples of `m₀` work; otherwise the
Dirichlet witnesses escape every finite bound.) -/
theorem approx_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → ℝ)
    {ε : ℝ} (hε : 0 < ε) (M : ℕ) :
    ∃ m : ℕ, M < m ∧ ∀ i, ∃ k : ℤ, |(m : ℝ) * α i - k| < ε := by
  classical
  by_cases hex : ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ i, ∃ k : ℤ, (m₀ : ℝ) * α i = k
  · obtain ⟨m₀, hm₀, h₀⟩ := hex
    refine ⟨m₀ * (M + 1), lt_of_lt_of_le (Nat.lt_succ_self M) ?_, fun i => ?_⟩
    · have h1 : 1 * (M + 1) ≤ m₀ * (M + 1) := Nat.mul_le_mul hm₀ (le_refl (M + 1))
      rwa [one_mul] at h1
    · obtain ⟨k, hk⟩ := h₀ i
      refine ⟨((M + 1 : ℕ) : ℤ) * k, ?_⟩
      have e : ((m₀ * (M + 1) : ℕ) : ℝ) * α i - ((((M + 1 : ℕ) : ℤ) * k : ℤ) : ℝ)
          = ((M + 1 : ℕ) : ℝ) * ((m₀ : ℝ) * α i - (k : ℝ)) := by
        push_cast; ring
      rw [e, hk, sub_self, mul_zero, abs_zero]
      exact hε
  · push Not at hex
    obtain ⟨i₀, -⟩ := hex 1 (le_refl 1)
    set i_of : ℕ → ι :=
      fun m => if hm : 1 ≤ m then Classical.choose (hex m hm) else i₀ with hi_of_def
    have hi_of : ∀ (m : ℕ) (hm : 1 ≤ m), ∀ k : ℤ, (m : ℝ) * α (i_of m) ≠ (k : ℝ) := by
      intro m hm
      have hdef : i_of m = Classical.choose (hex m hm) := by
        rw [hi_of_def]; exact dif_pos hm
      rw [hdef]
      exact Classical.choose_spec (hex m hm)
    set M' := max M 1 with hM'
    have hM'1 : 1 ≤ M' := hM' ▸ le_max_right M 1
    have hdist : ∀ m : ℕ, 1 ≤ m →
        0 < |(m : ℝ) * α (i_of m) - (round ((m : ℝ) * α (i_of m)) : ℝ)| :=
      fun m hm => abs_pos.mpr (fun h => hi_of m hm _ (sub_eq_zero.mp h))
    set S : Finset ℝ := (Finset.Icc 1 M').image
      (fun m : ℕ => |(m : ℝ) * α (i_of m) - (round ((m : ℝ) * α (i_of m)) : ℝ)|) with hS
    have hSne : S.Nonempty := by
      have h : (Finset.Icc 1 M').Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hM'1⟩⟩
      exact Finset.image_nonempty.mpr h
    set η₀ := S.min' hSne with hη₀
    have hη₀pos : 0 < η₀ := by
      have hm : S.min' hSne ∈ S := Finset.min'_mem S hSne
      have hm2 : S.min' hSne ∈ (Finset.Icc 1 M').image
          (fun m : ℕ => |(m : ℝ) * α (i_of m) - (round ((m : ℝ) * α (i_of m)) : ℝ)|) := hm
      obtain ⟨m, hmIcc, hmEq⟩ := Finset.mem_image.mp hm2
      show 0 < S.min' hSne
      rw [← hmEq]
      exact hdist m (Finset.mem_Icc.mp hmIcc).1
    have hη₀le : ∀ m ∈ Finset.Icc 1 M',
        η₀ ≤ |(m : ℝ) * α (i_of m) - (round ((m : ℝ) * α (i_of m)) : ℝ)| := by
      intro m hm
      have hmem : |(m : ℝ) * α (i_of m) - (round ((m : ℝ) * α (i_of m)) : ℝ)| ∈ S :=
        Finset.mem_image.mpr ⟨m, hm, rfl⟩
      show S.min' hSne ≤ _
      exact Finset.min'_le _ _ hmem
    obtain ⟨N, hN⟩ := exists_nat_gt (max (2 : ℝ) (max (1 / η₀) (1 / ε)))
    have hN2 : 2 ≤ N := by
      have h2 : (2 : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN
      have h3 : 2 < N := by exact_mod_cast h2
      exact h3.le
    have hNpos : 0 < N := lt_of_lt_of_le (by norm_num) hN2
    have hNε : (1 : ℝ) / N < ε := by
      have h1 : (1 : ℝ) / ε < N :=
        lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hN
      exact (one_div_lt (Nat.cast_pos.mpr hNpos) hε).mpr h1
    have hNη : (1 : ℝ) / N < η₀ := by
      have h1 : (1 : ℝ) / η₀ < N :=
        lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hN
      exact (one_div_lt (Nat.cast_pos.mpr hNpos) hη₀pos).mpr h1
    obtain ⟨m, hm1, -, hmi⟩ := simultaneous_dirichlet α hNpos
    have hmgt : M' < m := by
      by_contra hle
      push Not at hle
      have hmIcc : m ∈ Finset.Icc 1 M' := Finset.mem_Icc.mpr ⟨hm1, hle⟩
      obtain ⟨k, hk⟩ := hmi (i_of m)
      have hround : round ((m : ℝ) * α (i_of m)) = k := by
        have hr1 := abs_sub_round ((m : ℝ) * α (i_of m))
        have hhalf : (1 : ℝ) / N ≤ 1 / 2 := by
          apply one_div_le_one_div_of_le (by norm_num)
          exact_mod_cast hN2
        have hcast : |((round ((m : ℝ) * α (i_of m)) : ℤ) : ℝ) - (k : ℝ)| < 1 := by
          have tri := abs_sub_le (((round ((m : ℝ) * α (i_of m)) : ℤ) : ℝ))
            ((m : ℝ) * α (i_of m)) (k : ℝ)
          rw [abs_sub_comm (((round ((m : ℝ) * α (i_of m)) : ℤ) : ℝ))
            ((m : ℝ) * α (i_of m))] at tri
          linarith [hr1, hk, hhalf]
        have hzi : |round ((m : ℝ) * α (i_of m)) - k| < 1 := by
          rw [← Int.cast_sub, ← Int.cast_abs] at hcast
          exact_mod_cast hcast
        exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp hzi)
      have e1 := hη₀le m hmIcc
      rw [hround] at e1
      linarith [hk, hNη, e1]
    refine ⟨m, lt_of_le_of_lt (hM' ▸ le_max_left M 1) hmgt, fun i => ?_⟩
    obtain ⟨k, hk⟩ := hmi i
    exact ⟨k, lt_trans hk hNε⟩

end Erdos124.Lead
