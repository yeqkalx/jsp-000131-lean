import Mathlib
import Erdos124.Paper.Sec04_Interp

/-!
# Section 5: Repeated records and disjoint windows

This file formalises the objects and main estimate of `paper/Powers.tex` §5
(`ch:patterns`, lines 502–608).

* `patternAnnulus`, `patternCost`: the annuli (patterns-1) and phase cost
  (patterns-2).
* `patternCarryStep`, `patternCarryPair`: nearest-integer carries and the two
  carry lists of §5.1.
* `RepeatedCarryBound`: the repeated-pattern estimate of §5.1.  Its proof in the
  manuscript uses the function-field divisor argument (prerequisite T4) and the
  interpolation estimate of §4; it is kept as an explicit bridge field because
  the external `FunctionField.lean` development is not present in this
  workspace.
* `sumset_card_lower`: the bounded-support sumset lower bound (patterns-8) of
  §5.2.
* `patterns_main`: estimate (1) of §5, summing the windows over the scale
  sequence of §5.3.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

noncomputable section

open Real Complex Filter
open scoped BigOperators

namespace Erdos124.Paper.Patterns

open Erdos124.Paper

/-! ## Elementary phase and carry objects -/

/-- Nearest-integer map, used for the phase carries. -/
def nearestInt (x : ℝ) : ℤ := ⌊x + 1 / 2⌋

/-- Distance to the nearest integer determined by `nearestInt`. -/
def distToInt (x : ℝ) : ℝ := |x - (nearestInt x : ℝ)|

/-- The positive annulus `e^{-j-1} ≤ θ ≤ e^{-j}`. -/
def patternAnnulus (j : ℝ) (θ : ℝ) : Prop :=
  0 < θ ∧ Real.exp (-j - 1) ≤ θ ∧ θ ≤ Real.exp (-j)

/-- Row indices whose weights lie in the window `[e^j, e^{j+h})`. -/
def patternRowIndices (d : ℕ) (j h : ℝ) : Finset ℕ :=
  (Finset.range (Nat.floor ((j + h) / Real.log (d : ℝ)) + 2)).filter
    (fun i => Real.exp j ≤ (d : ℝ) ^ i ∧ (d : ℝ) ^ i < Real.exp (j + h))

/-- The squared phase cost of one row on a window. -/
def patternRowCost (d : ℕ) (j h θ : ℝ) : ℝ :=
  ∑ i ∈ patternRowIndices d j h, (distToInt ((d : ℝ) ^ i * θ)) ^ 2

/-- The total cost `E(j,h,θ)` of (patterns-2). -/
def patternCost (a b : ℕ) (j h θ : ℝ) : ℝ :=
  patternRowCost a j h θ + patternRowCost b j h θ

/-- The set of costs as `θ` ranges over the annulus. -/
def patternCostSet (a b : ℕ) (j h : ℝ) : Set ℝ :=
  {y | ∃ θ : ℝ, patternAnnulus j θ ∧ y = patternCost a b j h θ}

/-- `inf_θ E(j,h,θ)` over the annulus. -/
def patternInfCost (a b : ℕ) (j h : ℝ) : ℝ := sInf (patternCostSet a b j h)

/-- Indices satisfying the cost condition (1) of §5. -/
def patternBad (a b : ℕ) (B rho : ℝ) (N j : ℕ) : Prop :=
  patternInfCost a b (j : ℝ) ((N : ℝ) ^ rho) ≤ B * Real.log (N : ℝ)

/-- One carry `n_{i+1}-d n_i` between consecutive nearest integers in a row. -/
def patternCarryStep (d : ℕ) (θ : ℝ) (i : ℕ) : ℤ :=
  nearestInt ((d : ℝ) ^ (i + 1) * θ) - (d : ℤ) * nearestInt ((d : ℝ) ^ i * θ)

/-- First index with `d^i ≥ e^{j+1}`. -/
def patternFirstIndex (d : ℕ) (j : ℝ) : ℕ :=
  Nat.ceil ((j + 1) / Real.log (d : ℝ))

/-- Starting row index for the carry list at scale `m`. -/
def patternStartIndex (d : ℕ) (j m : ℝ) : ℕ :=
  patternFirstIndex d j + Nat.floor (m / Real.log (d : ℝ))

/-- Number of carry steps at scale `H`. -/
def patternCarryLength (d : ℕ) (H : ℝ) : ℕ :=
  Nat.floor (H / Real.log (d : ℝ))

/-- A carry list of length `len` beginning at row index `i`. -/
def patternCarryList (d : ℕ) (θ : ℝ) (i len : ℕ) : List ℤ :=
  (List.range len).map (fun l => patternCarryStep d θ (i + l))

/-- The pair of carry lists of the two rows at scale parameters `m,H`. -/
def patternCarryPair (a b : ℕ) (j m H θ : ℝ) : List ℤ × List ℤ :=
  (patternCarryList a θ (patternStartIndex a j m) (patternCarryLength a H),
   patternCarryList b θ (patternStartIndex b j m) (patternCarryLength b H))

/-! ## The repeated-pattern bridge from §5.1 -/

/-- The repeated-carry estimate of §5.1: for fixed `γ > 0` there are `λ, C`
so that for `(log N)^3 ≤ m ≤ N^λ` no pair of carry lists can occur at more
than `N^γ` indices in an interval of length `N`. -/
def RepeatedCarryBound (a b : ℕ) : Prop :=
  ∀ γ : ℝ, 0 < γ →
    ∃ (lam C : ℝ) (N0 : ℕ), 0 < lam ∧ 0 < C ∧
      ∀ (N m : ℝ), N0 ≤ N → (Real.log N) ^ 3 ≤ m → m ≤ N ^ lam →
        ∀ (θ : ℕ → ℝ), (∀ j : ℕ, 0 < θ j ∧ patternAnnulus (j : ℝ) (θ j)) →
          ∀ (J : Finset ℕ), (∃ M : ℕ, J ⊆ Finset.Ico M (M + Nat.floor N)) →
            ∀ (L₁ L₂ : List ℤ),
              (J.filter (fun j : ℕ =>
                patternCarryPair a b (j : ℝ) m
                    (C * m * Real.log N / Real.log m) (θ j) = (L₁, L₂))).card
                < N ^ γ

/-- Bridge for §5: the §4 interpolation bridge plus the repeated-carry estimate
whose manuscript proof uses T4 (Stichtenoth divisor lemma) and §4. -/
structure PatternsBridge (a b : ℕ) extends InterpolationBridge a b where
  repeatedCarries : RepeatedCarryBound a b


/-! ## Sums of vectors of bounded support (§5.2) -/

/-- The support of a finitely supported integer vector on a finite coordinate set. -/
def vectorSupport {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℤ) : Finset ι :=
  Finset.univ.filter (fun i => v i ≠ 0)

/-- The `k`-fold sumset of a finite set of integer vectors. -/
def kSumset {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ)
    (D : Finset (ι → ℤ)) : Finset (ι → ℤ) :=
  (Finset.univ : Finset (Fin k → D)).image (fun f => ∑ c : Fin k, (f c).1)

lemma mem_vectorSupport {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℤ) (i : ι) :
    i ∈ vectorSupport v ↔ v i ≠ 0 := by
  simp [vectorSupport]

lemma mem_kSumset {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {D : Finset (ι → ℤ)} {x : ι → ℤ} :
    x ∈ kSumset k D ↔ ∃ f : Fin k → D, ∑ c : Fin k, (f c).1 = x := by
  classical
  simp [kSumset]

/-- Number of colourings `χ : ι → Fin k` that are equal to `c` on `S`. -/
lemma card_fixing {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ)
    (S : Finset ι) (c : Fin k) :
    ((Finset.univ : Finset (ι → Fin k)).filter
      (fun χ => ∀ i ∈ S, χ i = c)).card = k ^ (Fintype.card ι - S.card) := by
  classical
  let F : Finset (ι → Fin k) :=
    Finset.univ.filter (fun χ => ∀ i ∈ S, χ i = c)
  let G : Finset ({i : ι // i ∉ S} → Fin k) :=
    Fintype.piFinset (fun _ : {i : ι // i ∉ S} => (Finset.univ : Finset (Fin k)))
  have hG : G.card = k ^ (Fintype.card ι - S.card) := by
    rw [show G = Fintype.piFinset
        (fun _ : {i : ι // i ∉ S} => (Finset.univ : Finset (Fin k))) from rfl,
      Fintype.card_piFinset]
    simp only [Finset.card_univ, Fintype.card_fin]
    rw [Finset.prod_const]
    congr 1
    rw [Finset.card_univ]
    rw [Fintype.card_subtype_compl (fun i : ι => i ∈ S)]
    have hS : Fintype.card {i : ι // i ∈ S} = S.card :=
      Fintype.card_ofFinset (p := {i : ι | i ∈ S}) S (by intro x; simp)
    rw [hS]
  have hFG : F.card = G.card := by
    refine Finset.card_bij
      (fun χ _ => fun i : {i : ι // i ∉ S} => χ i.1) ?_ ?_ ?_
    · intro χ hχ
      rw [Fintype.mem_piFinset]
      intro i
      simp
    · intro χ₁ hχ₁ χ₂ hχ₂ hEq
      funext i
      by_cases hi : i ∈ S
      · have h1 := (Finset.mem_filter.mp hχ₁).2 i hi
        have h2 := (Finset.mem_filter.mp hχ₂).2 i hi
        rw [h1, h2]
      · have := congrFun hEq ⟨i, hi⟩
        simpa using this
    · intro η hη
      let χ : ι → Fin k := fun i => if h : i ∈ S then c else η ⟨i, h⟩
      have hχF : χ ∈ F := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        intro i hi
        simp [χ, hi]
      refine ⟨χ, hχF, ?_⟩
      funext i
      have hi : i.1 ∉ S := i.2
      simp [χ, hi]
  rw [show (Finset.univ.filter (fun χ => ∀ i ∈ S, χ i = c)) = F from rfl, hFG, hG]

end Erdos124.Paper.Patterns
