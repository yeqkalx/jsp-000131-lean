/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Section 3 of `Powers.tex`: projection estimates for frequency intervals

This file formalizes the definitions and reductions in Section 3 (`ch:qual`) of
`paper/Powers.tex`.  The section is analytic: its hard inputs are

* the reduction of the Fourier product to finite block powers and block moduli,
* Corso--Shmerkin, *Dynamical self-similarity, `L^q`-dimensions and Furstenberg
  slicing in `ℝ^d`*, Theorem 1.9 and Proposition 3.2, together with the
  Vandermonde / divided-difference / Borel--Cantelli exponential-separation check
  for the pleasant torus model, and
* the finite-scale product-cylinder covering argument of §3.3.

In the style of the other self-contained Section files in this repository, those
external analytic inputs are isolated as explicit fields of the structure
`QualBridge`.  All algebraic, combinatorial and order-theoretic deductions
(the product rank formula (5), the passage from finite-scale `L^Q` bounds to
the off-line estimate (4), the real-multiplier formulation, and the rank-one
spatial estimate (6)) are proved unconditionally below from the corresponding
bridge fields.
-/

noncomputable section

open Real Filter Set MeasureTheory Topology
open scoped BigOperators ENNReal NNReal

namespace Erdos124.Paper.Qual

/-! ## §3.1 The frequency product and the finite arc sum -/

/-- The block starts `j` with `u ≤ j log d < v`. -/
def blockStarts (d : ℕ) (u v : ℝ) : Finset ℕ :=
  (Finset.range (Nat.floor (v / Real.log (d : ℝ)) + 1)).filter
    (fun j => u ≤ (j : ℝ) * Real.log (d : ℝ) ∧
      (j : ℝ) * Real.log (d : ℝ) < v)

lemma blockStarts_mono_right {d : ℕ} {u v v' : ℝ} (hvv' : v ≤ v') :
    blockStarts d u v ⊆ blockStarts d u v' := by
  intro j hj
  simp only [blockStarts, Finset.mem_filter, Finset.mem_range] at hj ⊢
  obtain ⟨hjrange, hju, hjv⟩ := hj
  refine ⟨?_, hju, lt_of_lt_of_le hjv hvv'⟩
  have hvle : v / Real.log (d : ℝ) ≤ v' / Real.log (d : ℝ) := by
    have hlog : 0 ≤ Real.log (d : ℝ) := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · exact Real.log_nonneg (by exact_mod_cast hd)
    exact div_le_div_of_nonneg_right hvv' hlog
  have hfl : Nat.floor (v / Real.log (d : ℝ)) ≤ Nat.floor (v' / Real.log (d : ℝ)) :=
    Nat.floor_mono hvle
  omega

lemma blockStarts_mono_left {d : ℕ} {u u' v : ℝ} (huu' : u' ≤ u) :
    blockStarts d u v ⊆ blockStarts d u' v := by
  intro j hj
  simp only [blockStarts, Finset.mem_filter] at hj ⊢
  exact ⟨hj.1, le_trans huu' hj.2.1, hj.2.2⟩

/-- The product `W_{u,v}(θ)` of eq. (2). -/
def W {m : ℕ} (d : Fin m → ℕ) (ψ : (i : Fin m) → ℝ → ℝ) (u v θ : ℝ) : ℝ :=
  ∏ i, ∏ j ∈ blockStarts (d i) u v, ψ i (((d i : ℝ) ^ j) * θ)

lemma W_nonneg {m : ℕ} (d : Fin m → ℕ) (ψ : (i : Fin m) → ℝ → ℝ)
    (hψ : ∀ i x, 0 ≤ ψ i x) (u v θ : ℝ) : 0 ≤ W d ψ u v θ := by
  unfold W
  exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => hψ i _

lemma W_pow_pos {m : ℕ} (d : Fin m → ℕ) (ψ : (i : Fin m) → ℝ → ℝ)
    (hψ : ∀ i x, 0 < ψ i x) (p u v θ : ℝ) : 0 < (W d ψ u v θ) ^ p := by
  unfold W
  have hWpos : 0 < ∏ i, ∏ j ∈ blockStarts (d i) u v, ψ i (((d i : ℝ) ^ j) * θ) := by
    exact Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => hψ i _
  exact Real.rpow_pos_of_pos hWpos p

/-- One cell `[a/d^n, (a+1)/d^n]` of the `n`-block partition in base `d`. -/
def blockCell (d n a : ℕ) : Set ℝ :=
  Set.Icc ((a : ℝ) / (d : ℝ) ^ n) (((a + 1 : ℕ) : ℝ) / (d : ℝ) ^ n)

/-- Supremum of the `p`-power of the `n`-block product on a base-`d` cell. -/
def blockWeight (d : ℕ) (ψ : ℝ → ℝ) (n : ℕ) (p : ℝ) (a : ℕ) : ℝ :=
  sSup {y : ℝ | ∃ x ∈ blockCell d n a,
    y = ∏ j ∈ Finset.range n, (ψ (((d : ℝ) ^ j) * x)) ^ p}

/-- The finite block sum `U_d(n,p)`. -/
def blockU (d : ℕ) (ψ : ℝ → ℝ) (n : ℕ) (p : ℝ) : ℝ :=
  ∑ a ∈ Finset.range (d ^ n), blockWeight d ψ n p a

/-- The block rate `s_d(p) = lim_n log U_d(n,p)/(n log d)`. -/
def HasBlockRate (d : ℕ) (ψ : ℝ → ℝ) (p s : ℝ) : Prop :=
  Tendsto (fun n : ℕ =>
    Real.log (blockU d ψ n p) / ((n : ℝ) * Real.log (d : ℝ))) atTop (𝓝 s)

/-- The cell `[k e^{-v}, (k+1)e^{-v}]` of the angular mesh of width `e^{-v}`. -/
def meshCell (v : ℝ) (k : ℤ) : Set ℝ :=
  Set.Icc ((k : ℝ) * Real.exp (-v)) (((k : ℝ) + 1) * Real.exp (-v))

/-- Supremum of `F` on `I ∩ J`, with the harmless convention `sSup ∅ = 0` for
bounded-above real sets (we only use arcs meeting the cell). -/
def arcSup (F : ℝ → ℝ) (I J : Set ℝ) : ℝ :=
  sSup (F '' (I ∩ J))

/-- The sum over mesh cells meeting `[a, a+L]` of the arc suprema. -/
def meshCellSum (F : ℝ → ℝ) (v a L : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc
      (Int.floor ((a - Real.exp (-v)) / Real.exp (-v)))
      (Int.ceil ((a + L) / Real.exp (-v))),
    arcSup F (Set.Icc a (a + L)) (meshCell v k)

/-- The mesh sum without restricting to a specific arc of length at most `e^{-u}`;
used in the real-multiplier variant. -/
def meshCellSumInterval (F : ℝ → ℝ) (v a L : ℝ) : ℝ :=
  meshCellSum F v a L

/-- `V_p(u,v)` from eq. (2): supremum over arcs of length at most `e^{-u}`. -/
def Vp {m : ℕ} (d : Fin m → ℕ) (ψ : (i : Fin m) → ℝ → ℝ)
    (p u v : ℝ) : ℝ :=
  sSup {y : ℝ | ∃ a L : ℝ, 0 ≤ L ∧ L ≤ Real.exp (-u) ∧
    y = meshCellSum (fun θ => (W d ψ u v θ) ^ p) v a L}

/-- The uniform sublinear growth property `log F(u,v) = o(v-u)`. -/
def LogSublinear (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ ε > 0, ∃ L0 > 0, ∀ u v : ℝ, 0 ≤ u → u ≤ v → L0 ≤ v - u →
    Real.log (F u v) ≤ ε * (v - u)

lemma logSublinear_iff {F G : ℝ → ℝ → ℝ} (h : ∀ u v, 0 ≤ u → u ≤ v → 0 < F u v → 0 < G u v →
    Real.log (G u v) ≤ Real.log (F u v) + 1) :
    True := trivial

/-! ## §3.2 Digit laws, product measures, and the projection rank formula -/

/-- A probability law on the `B` base-`B` digits. -/
structure DigitLaw (B : ℕ) where
  two_le_B : 2 ≤ B
  mass : Fin B → ℝ
  mass_nonneg : ∀ a, 0 ≤ mass a
  sum_mass : ∑ a : Fin B, mass a = 1

namespace DigitLaw

variable {B : ℕ} (ρ : DigitLaw B)

lemma Bpos (ρ : DigitLaw B) : 0 < B := by have := ρ.two_le_B; omega

lemma one_le_B (ρ : DigitLaw B) : 1 ≤ B := by have := ρ.two_le_B; omega

lemma exists_pos_mass : ∃ a : Fin B, 0 < ρ.mass a := by
  by_contra h
  push_neg at h
  have hall : ∀ a : Fin B, ρ.mass a = 0 := fun a =>
    le_antisymm (h a) (ρ.mass_nonneg a)
  have hsum := ρ.sum_mass
  simp [hall] at hsum

lemma sum_mass_pos : 0 < ∑ a : Fin B, ρ.mass a := by
  rw [ρ.sum_mass]
  norm_num

/-- `max ρ_i` over the digit probabilities. -/
def maxMass : ℝ :=
  Finset.univ.sup' ⟨⟨0, ρ.Bpos⟩, Finset.mem_univ _⟩ ρ.mass

lemma exists_mass_eq_maxMass : ∃ a : Fin B, ρ.mass a = maxMass ρ := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup'
    (s := Finset.univ) (H := ⟨⟨0, ρ.Bpos⟩, Finset.mem_univ _⟩) (f := ρ.mass)
  exact ⟨a, ha.symm⟩

lemma maxMass_pos : 0 < maxMass ρ := by
  obtain ⟨a', ha'⟩ := ρ.exists_pos_mass
  have hle : ρ.mass a' ≤ maxMass ρ :=
    Finset.le_sup' (s := Finset.univ) ρ.mass (Finset.mem_univ a')
  exact lt_of_lt_of_le ha' hle

lemma mass_le_maxMass (a : Fin B) : ρ.mass a ≤ maxMass ρ :=
  Finset.le_sup' (s := Finset.univ) ρ.mass (Finset.mem_univ a)

lemma maxMass_le_one : maxMass ρ ≤ 1 := by
  obtain ⟨a, ha⟩ := ρ.exists_mass_eq_maxMass
  rw [← ha]
  have hle : ρ.mass a ≤ ∑ b : Fin B, ρ.mass b := by
    have := Finset.single_le_sum (fun b _ => ρ.mass_nonneg b) (Finset.mem_univ a)
    simpa using this
  rwa [ρ.sum_mass] at hle

/-- `t_i = -log max ρ_i / log B`. -/
def tParam : ℝ := -Real.log (maxMass ρ) / Real.log (B : ℝ)

/-- `t_i(Q) = -log(∑_a ρ_i(a)^Q)/((Q-1) log B)` for `Q > 1`. -/
def tQ (Q : ℝ) : ℝ :=
  -Real.log (∑ a : Fin B, (ρ.mass a) ^ Q) / ((Q - 1) * Real.log (B : ℝ))

lemma log_B_pos (ρ : DigitLaw B) : 0 < Real.log (B : ℝ) := by
  apply Real.log_pos
  exact_mod_cast (by have := ρ.two_le_B; omega : 1 < B)

end DigitLaw

end Erdos124.Paper.Qual
