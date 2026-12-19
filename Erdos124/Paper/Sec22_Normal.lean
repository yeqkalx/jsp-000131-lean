import Mathlib

/-!
# Section 22: A Gaussian recurrence in fifteen normal directions

This file formalises the objects and estimates of `paper/Powers.tex` §22
(`ch:normal`, lines 2195–2483) for the two exceptional triples
`{3, 4, 6}` and `{3, 4, 7}`.

The concrete definitions (the fair window laws, the normal form `𝒻_{t,x}`,
the supremum `B(t,g)`, the damping tests `U_A`, the squared phase costs `Λ` and
`Λ_*`, and the annular coefficients `D_s(v)`) are unconditional.  The analytic
estimates of the paper — equations (1) and (4)–(13) of §22 — are **not** proved
here: they are the remaining input for the two exceptional triples.  The
terminal identity (14), which is purely algebraic, and the bound that follows
from it are proved below.
-/

noncomputable section

open Real Complex MeasureTheory Filter
open scoped BigOperators Real

namespace Erdos124.Paper.Normal

/-! ## The exceptional triples and retained labels -/

/-- The triple `{3, 4, 6}`. -/
def triple346 : Finset ℕ := {3, 4, 6}

/-- The triple `{3, 4, 7}`. -/
def triple347 : Finset ℕ := {3, 4, 7}

/-- The two exceptional triples of the manuscript. -/
def ExceptionalTriple (D : Finset ℕ) : Prop := D = triple346 ∨ D = triple347

/-- The weight `d ^ j` of the labelled power `(d, j)`. -/
def labelWeight (p : ℕ × ℕ) : ℕ := p.1 ^ p.2

/-- The labels of the rows `D` whose weights lie in the dyadic window
`[2^a, 2^b)`, after a fixed finite deletion `del` of labels. -/
def windowLabels (D : Finset ℕ) (del : Finset (ℕ × ℕ)) (a b : ℕ) : Finset (ℕ × ℕ) :=
  (D ×ˢ Finset.range (b + 1)).filter
    (fun p => p ∉ del ∧ 2 ^ a ≤ labelWeight p ∧ labelWeight p < 2 ^ b)

theorem mem_windowLabels {D : Finset ℕ} {del : Finset (ℕ × ℕ)} {a b : ℕ} {p : ℕ × ℕ} :
    p ∈ windowLabels D del a b ↔
      p.1 ∈ D ∧ p.2 ≤ b ∧ p ∉ del ∧ 2 ^ a ≤ labelWeight p ∧ labelWeight p < 2 ^ b := by
  simp only [windowLabels, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨hd, hj⟩, hnot, hlo, hhi⟩
    exact ⟨hd, Nat.lt_succ_iff.mp hj, hnot, hlo, hhi⟩
  · rintro ⟨hd, hj, hnot, hlo, hhi⟩
    exact ⟨⟨hd, Nat.lt_succ_iff.mpr hj⟩, hnot, hlo, hhi⟩

/-- The total weight in a dyadic window. -/
def windowWeight (D : Finset ℕ) (del : Finset (ℕ × ℕ)) (a b : ℕ) : ℕ :=
  ∑ p ∈ windowLabels D del a b, labelWeight p

/-! ## Finitely supported integer masses -/

/-- A finitely supported nonnegative real mass on `ℤ`, supported in `[0, bound]`. -/
structure FinMass where
  bound : ℕ
  val : ℤ → ℝ
  nonneg : ∀ s, 0 ≤ val s
  zero_of_lt : ∀ s, s < 0 → val s = 0
  zero_of_gt : ∀ s, (bound : ℤ) < s → val s = 0

@[ext] theorem FinMass.ext {m₁ m₂ : FinMass} (hb : m₁.bound = m₂.bound)
    (hv : m₁.val = m₂.val) : m₁ = m₂ := by
  cases m₁; cases m₂; simp only at hb hv; subst hb; subst hv; rfl

/-- The total mass of a finite mass function. -/
def totalMass (m : FinMass) : ℝ :=
  ∑ s ∈ Finset.Icc (0 : ℤ) m.bound, m.val s

theorem totalMass_nonneg (m : FinMass) : 0 ≤ totalMass m :=
  Finset.sum_nonneg fun s _ => m.nonneg s

/-- The point mass of size `c ≥ 0` at `0`. -/
def diracMass (c : ℝ) (hc : 0 ≤ c) : FinMass where
  bound := 0
  val := fun s => if s = 0 then c else 0
  nonneg := by
    intro s
    split_ifs with hs
    · exact hc
    · exact le_rfl
  zero_of_lt := by
    intro s hs
    have hs0 : s ≠ 0 := by omega
    simp [hs0]
  zero_of_gt := by
    intro s hs
    have hs0 : s ≠ 0 := by omega
    simp [hs0]

theorem diracMass_val (c : ℝ) (hc : 0 ≤ c) (s : ℤ) :
    (diracMass c hc).val s = if s = 0 then c else 0 := rfl

/-- Convolution of two finite masses. -/
def conv (m₁ m₂ : FinMass) : FinMass where
  bound := m₁.bound + m₂.bound
  val := fun s => ∑ r ∈ Finset.Icc (0 : ℤ) m₁.bound, m₁.val r * m₂.val (s - r)
  nonneg := by
    intro s
    refine Finset.sum_nonneg fun r _ => mul_nonneg (m₁.nonneg r) (m₂.nonneg _)
  zero_of_lt := by
    intro s hs
    refine Finset.sum_eq_zero fun r hr => ?_
    have hr0 : (0 : ℤ) ≤ r := (Finset.mem_Icc.mp hr).1
    have hneg : s - r < 0 := by omega
    rw [m₂.zero_of_lt _ hneg, mul_zero]
  zero_of_gt := by
    intro s hs
    refine Finset.sum_eq_zero fun r hr => ?_
    have hrle : r ≤ (m₁.bound : ℤ) := (Finset.mem_Icc.mp hr).2
    have hb : ((m₁.bound + m₂.bound : ℕ) : ℤ) < s := by
      simpa using hs
    have hcast : (m₁.bound : ℤ) + (m₂.bound : ℤ) < s := by exact_mod_cast hb
    have hgt : (m₂.bound : ℤ) < s - r := by omega
    rw [m₂.zero_of_gt _ hgt, mul_zero]

/-- Scaling a finite mass by a nonnegative constant. -/
def scaleMass (c : ℝ) (hc : 0 ≤ c) (m : FinMass) : FinMass where
  bound := m.bound
  val := fun s => c * m.val s
  nonneg := fun s => mul_nonneg hc (m.nonneg s)
  zero_of_lt := fun s hs => by rw [m.zero_of_lt _ hs, mul_zero]
  zero_of_gt := fun s hs => by rw [m.zero_of_gt _ hs, mul_zero]

/-! ## The fair window law -/

/-- Number of subsets of `L` whose total weight equals `s`. -/
def subsetSumCount (L : Finset (ℕ × ℕ)) (s : ℤ) : ℕ :=
  (L.powerset.filter (fun T => ((∑ p ∈ T, labelWeight p : ℕ) : ℤ) = s)).card

theorem subsetSumCount_zero_of_lt (L : Finset (ℕ × ℕ)) {s : ℤ} (hs : s < 0) :
    subsetSumCount L s = 0 := by
  classical
  unfold subsetSumCount
  refine Finset.card_eq_zero.mpr ?_
  rw [Finset.eq_empty_iff_forall_notMem]
  intro T hT
  rw [Finset.mem_filter] at hT
  have h0 : (0 : ℤ) ≤ ((∑ p ∈ T, labelWeight p : ℕ) : ℤ) := by
    exact_mod_cast Nat.zero_le _
  have := hT.2
  omega

theorem subsetSumCount_zero_of_gt (L : Finset (ℕ × ℕ)) {s : ℤ}
    (hs : ((∑ p ∈ L, labelWeight p : ℕ) : ℤ) < s) :
    subsetSumCount L s = 0 := by
  classical
  unfold subsetSumCount
  refine Finset.card_eq_zero.mpr ?_
  rw [Finset.eq_empty_iff_forall_notMem]
  intro T hT
  rw [Finset.mem_filter] at hT
  have hsub : T ⊆ L := Finset.mem_powerset.mp hT.1
  have hle : (∑ p ∈ T, labelWeight p : ℕ) ≤ ∑ p ∈ L, labelWeight p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  have hleZ : ((∑ p ∈ T, labelWeight p : ℕ) : ℤ) ≤ ((∑ p ∈ L, labelWeight p : ℕ) : ℤ) := by
    exact_mod_cast hle
  have := hT.2
  omega

/-- The fair law of the subset sum of the labels in a dyadic window. -/
def windowMass (D : Finset ℕ) (del : Finset (ℕ × ℕ)) (a b : ℕ) : FinMass where
  bound := windowWeight D del a b
  val := fun s =>
    (subsetSumCount (windowLabels D del a b) s : ℝ) / (2 : ℝ) ^ (windowLabels D del a b).card
  nonneg := by
    intro s
    positivity
  zero_of_lt := by
    intro s hs
    rw [subsetSumCount_zero_of_lt _ hs]
    simp
  zero_of_gt := by
    intro s hs
    rw [subsetSumCount_zero_of_gt _ hs]
    simp

/-- The total mass of a window law is one. -/
theorem totalMass_windowMass (D : Finset ℕ) (del : Finset (ℕ × ℕ)) (a b : ℕ) :
    totalMass (windowMass D del a b) = 1 := by
  classical
  set L := windowLabels D del a b
  set C := (∑ p ∈ L, labelWeight p : ℕ)
  have hfiber : ∀ s ∈ Finset.Icc (0 : ℤ) (C : ℤ),
      (L.powerset.filter (fun T => ((∑ p ∈ T, labelWeight p : ℕ) : ℤ) = s)) =
        L.powerset.filter (fun T => ((∑ p ∈ T, labelWeight p : ℕ) : ℤ) = s) := fun _ _ => rfl
  have hpartition : ∀ T ∈ L.powerset,
      ((∑ p ∈ T, labelWeight p : ℕ) : ℤ) ∈ Finset.Icc (0 : ℤ) (C : ℤ) := by
    intro T hT
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · exact_mod_cast Nat.zero_le _
    · have hsub : T ⊆ L := Finset.mem_powerset.mp hT
      have hle : (∑ p ∈ T, labelWeight p : ℕ) ≤ C :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      exact_mod_cast hle
  have hsum : ∑ s ∈ Finset.Icc (0 : ℤ) (C : ℤ), subsetSumCount L s = 2 ^ L.card := by
    unfold subsetSumCount
    rw [← Finset.card_eq_sum_card_fiberwise hpartition (f := fun T => ((∑ p ∈ T, labelWeight p : ℕ) : ℤ))]
    simp
  unfold totalMass windowMass
  change ∑ s ∈ Finset.Icc (0 : ℤ) (windowWeight D del a b),
      (subsetSumCount L s : ℝ) / (2 : ℝ) ^ L.card = 1
  have hC : windowWeight D del a b = C := rfl
  rw [hC, ← Finset.sum_div]
  have hsumR : ∑ s ∈ Finset.Icc (0 : ℤ) (C : ℤ), ((subsetSumCount L s : ℕ) : ℝ) =
      ((2 ^ L.card : ℕ) : ℝ) := by
    exact_mod_cast hsum
  have hcast : ∑ s ∈ Finset.Icc (0 : ℤ) (C : ℤ), (subsetSumCount L s : ℝ) =
      ∑ s ∈ Finset.Icc (0 : ℤ) (C : ℤ), ((subsetSumCount L s : ℕ) : ℝ) := rfl
  rw [hcast, hsumR]
  push_cast
  rw [div_eq_one_iff_eq (by positivity)]

/-! ## Fourier transforms of finite masses -/

/-- The character `e(x) = exp(2π i x)`. -/
def e (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

@[simp] theorem e_zero : e 0 = 1 := by simp [e]

/-- Discrete Fourier transform of a finite mass. -/
def fourierMass (m : FinMass) (θ : ℝ) : ℂ :=
  ∑ s ∈ Finset.Icc (0 : ℤ) m.bound, (m.val s : ℂ) * e ((s : ℝ) * θ)

/-- Modulus of the Fourier transform. -/
def W (m : FinMass) (θ : ℝ) : ℝ := ‖fourierMass m θ‖

theorem W_nonneg (m : FinMass) (θ : ℝ) : 0 ≤ W m θ := norm_nonneg _

/-! ## Trigonometric polynomials -/

/-- A real trigonometric polynomial, stored by its finite list of Fourier
coefficients `coeff m` for the character `e(m θ)`. -/
structure TrigPoly where
  coeff : ℤ → ℝ
  supp : Finset ℤ
  zero_of_not_mem : ∀ m, m ∉ supp → coeff m = 0

/-- Nonnegativity of all Fourier coefficients. -/
def NonnegCoeffs (g : TrigPoly) : Prop := ∀ m, 0 ≤ g.coeff m

/-- The constant trigonometric polynomial `1`. -/
def TrigPoly.one : TrigPoly where
  coeff := fun m => if m = 0 then 1 else 0
  supp := {0}
  zero_of_not_mem := by
    intro m hm
    have h : m ≠ 0 := by simpa using hm
    simp [h]

/-- A constant trigonometric polynomial. -/
def TrigPoly.const (c : ℝ) : TrigPoly where
  coeff := fun m => if m = 0 then c else 0
  supp := {0}
  zero_of_not_mem := by
    intro m hm
    have h : m ≠ 0 := by simpa using hm
    simp [h]

/-- The product of two trigonometric polynomials. -/
def TrigPoly.mul (g h : TrigPoly) : TrigPoly where
  coeff k := ∑ i ∈ g.supp, ∑ j ∈ h.supp, if i + j = k then g.coeff i * h.coeff j else 0
  supp := (g.supp ×ˢ h.supp).image (fun p : ℤ × ℤ => p.1 + p.2)
  zero_of_not_mem k hk := by
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
    have hne : i + j ≠ k := by
      intro he
      apply hk
      exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hi, hj⟩, he⟩
    simp [hne]

theorem TrigPoly.one_nonnegCoeffs : NonnegCoeffs TrigPoly.one := by
  intro m
  unfold TrigPoly.one
  simp only
  split_ifs <;> norm_num

theorem TrigPoly.const_nonnegCoeffs {c : ℝ} (hc : 0 ≤ c) :
    NonnegCoeffs (TrigPoly.const c) := by
  intro m
  unfold TrigPoly.const
  simp only
  split_ifs <;> [exact hc; norm_num]

theorem TrigPoly.mul_nonnegCoeffs {g h : TrigPoly} (hg : NonnegCoeffs g) (hh : NonnegCoeffs h) :
    NonnegCoeffs (g.mul h) := by
  intro k
  unfold TrigPoly.mul
  simp only
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs
  · exact mul_nonneg (hg i) (hh j)
  · norm_num

/-- Evaluation of a trigonometric polynomial at an angle `θ`. -/
def TrigPoly.eval (g : TrigPoly) (θ : ℝ) : ℂ :=
  ∑ m ∈ g.supp, (g.coeff m : ℂ) * e ((m : ℝ) * θ)

/-- `B₀(y) = 1 - 10^{-3} sin²(π y)`. -/
def B0 (y : ℝ) : ℝ := 1 - (1 / 1000 : ℝ) * Real.sin (Real.pi * y) ^ 2

theorem B0_bounds (y : ℝ) : 999 / 1000 ≤ B0 y ∧ B0 y ≤ 1 := by
  unfold B0
  have hsin : 0 ≤ Real.sin (Real.pi * y) ^ 2 := sq_nonneg _
  have hsin1 : Real.sin (Real.pi * y) ^ 2 ≤ 1 := by
    have := Real.sin_le_one (Real.pi * y)
    have := Real.neg_one_le_sin (Real.pi * y)
    nlinarith [sq_abs (Real.sin (Real.pi * y))]
  constructor <;> nlinarith

theorem B0_pos (y : ℝ) : 0 < B0 y := by
  have := (B0_bounds y).1
  norm_num at this ⊢
  linarith

/-- Fourier coefficients of `B₀(w θ)`: `1999/2000` at `0` and `1/4000` at `±w`
(when `w > 0`); the value at `0` is `1` when `w = 0`. -/
def b0Coeff (w : ℕ) (k : ℤ) : ℝ :=
  if k = 0 then (if w = 0 then 1 else 1999 / 2000)
  else if k = (w : ℤ) ∨ k = -((w : ℤ)) then 1 / 4000 else 0

/-- The trigonometric polynomial `B₀(w θ)`. -/
def b0Poly (w : ℕ) : TrigPoly where
  coeff := b0Coeff w
  supp := {0, (w : ℤ), -((w : ℤ))}
  zero_of_not_mem := by
    intro k hk
    have h0 : k ≠ 0 := by simpa using fun h => hk (by simp [h])
    have h1 : k ≠ (w : ℤ) := by
      intro h; exact hk (by simp [h])
    have h2 : k ≠ -((w : ℤ)) := by
      intro h; exact hk (by simp [h])
    simp [b0Coeff, h0, h1, h2]

theorem b0Poly_nonnegCoeffs (w : ℕ) : NonnegCoeffs (b0Poly w) := by
  intro k
  unfold b0Poly b0Coeff
  simp only
  split_ifs <;> norm_num

/-- Product of `B₀(w θ)` over a list of weights. -/
def mulList : List ℕ → TrigPoly
  | [] => TrigPoly.one
  | w :: l => (b0Poly w).mul (mulList l)

theorem mulList_nonnegCoeffs (l : List ℕ) : NonnegCoeffs (mulList l) := by
  induction l with
  | nil => exact TrigPoly.one_nonnegCoeffs
  | cons w l ih => exact TrigPoly.mul_nonnegCoeffs (b0Poly_nonnegCoeffs w) ih

/-- The product test `U_A = ∏_{p ∈ A} B₀(w_p θ)` for a finite label set `A`. -/
def upoly (A : Finset (ℕ × ℕ)) : TrigPoly :=
  mulList (A.toList.map labelWeight)

theorem upoly_nonnegCoeffs (A : Finset (ℕ × ℕ)) : NonnegCoeffs (upoly A) :=
  mulList_nonnegCoeffs _

/-- The product test as a function on the circle. -/
def Uval (A : Finset (ℕ × ℕ)) (θ : ℝ) : ℝ :=
  ∏ p ∈ A, B0 ((labelWeight p : ℝ) * θ)

/-- The normalized Fejér test `Q_s` with `m_s = max(1, floor(2^s / 32))`. -/
def fejerCoeff (m : ℕ) (k : ℤ) : ℝ :=
  if k.natAbs < m then ((m - k.natAbs : ℕ) : ℝ) / (m : ℝ) ^ 2 else 0

/-- The Fejér test `Q_s`. -/
def fejerPoly (m : ℕ) : TrigPoly where
  coeff := fejerCoeff m
  supp := Finset.Icc (-(m : ℤ)) (m : ℤ)
  zero_of_not_mem := by
    intro k hk
    have hlt : ¬ k.natAbs < m := by
      intro h
      apply hk
      rw [Finset.mem_Icc]
      have h1 : k ≤ (k.natAbs : ℤ) := by omega
      have h2 : -(k.natAbs : ℤ) ≤ k := by omega
      omega
    simp [fejerCoeff, hlt]

theorem fejerPoly_nonnegCoeffs (m : ℕ) : NonnegCoeffs (fejerPoly m) := by
  intro k
  unfold fejerPoly fejerCoeff
  simp only
  split_ifs
  · positivity
  · exact le_rfl

/-- The Fejér radius `m_s = max(1, floor(2^s / 32))`. -/
def ms (s : ℕ) : ℕ := max 1 (Nat.floor ((2 : ℝ) ^ s / 32))

theorem ms_pos (s : ℕ) : 1 ≤ ms s := Nat.le_max_left _ _

/-! ## The sixteen-dimensional normal setup -/

/-- Integer sign vector `σ = (1,…,1,-1,…,-1)` with eight signs of each type. -/
def sigmaSign (i : Fin 16) : ℤ := if (i : ℕ) < 8 then 1 else -1

/-- The real sign vector `σ`. -/
def sigmaR (i : Fin 16) : ℝ := (sigmaSign i : ℝ)

/-- The vector `e = (1, …, 1)`. -/
def ones16 (_i : Fin 16) : ℝ := 1

/-- The Euclidean scalar product on `ℝ^16`. -/
def dot16 (u v : Fin 16 → ℝ) : ℝ := ∑ i, u i * v i

/-- Orthogonal projection onto `σ^⊥`. -/
def projP (u : Fin 16 → ℝ) : Fin 16 → ℝ :=
  fun i => u i - (dot16 u sigmaR / 16) * sigmaR i

/-- Coordinates `s_i - x` of a lattice vector shifted by the real centre `x`. -/
def shiftedPoint (s : Fin 16 → ℤ) (x : ℝ) : Fin 16 → ℝ :=
  fun i => (s i : ℝ) - x

/-- The integer vector `σ · s`. -/
def sigmaDotZ (s : Fin 16 → ℤ) : ℤ := ∑ i, sigmaSign i * s i

/-- The Gaussian factor in the definition of `𝒻_{t,x}`. -/
def gaussNormal (s : Fin 16 → ℤ) (X x : ℝ) : ℝ :=
  Real.exp (-Real.pi * dot16 (projP (shiftedPoint s x)) (projP (shiftedPoint s x)) / X ^ 2)

/-- The lattice cube `[0, bound]^{16}` supporting the sixteen-fold convolution. -/
def piRange (m : FinMass) : Finset (Fin 16 → ℤ) :=
  Fintype.piFinset (fun _ : Fin 16 => Finset.Icc (0 : ℤ) m.bound)

/-- The normal-space form `𝒻_{t,x}(g)` of equation (2). -/
def F (h : FinMass) (X x : ℝ) (g : TrigPoly) : ℝ :=
  X ^ (-15 : ℤ) *
    ∑ s ∈ piRange h,
      g.coeff (-(sigmaDotZ s)) * gaussNormal s X x * ∏ i : Fin 16, h.val (s i)

/-- The localized normal-space supremum `B(t,g)` of equation (2). -/
def B (h : FinMass) (X : ℝ) (g : TrigPoly) : ℝ :=
  ⨆ x : ℝ, F h X x g

/-! ## Algebra of the normal projection and the normal form -/

theorem sum_sigmaSign : ∑ i : Fin 16, sigmaSign i = 0 := by decide

theorem sum_sigmaR : ∑ i : Fin 16, sigmaR i = 0 := by
  unfold sigmaR
  exact_mod_cast sum_sigmaSign

theorem dot16_sigma_sigma : dot16 sigmaR sigmaR = 16 := by
  have hZ : ∑ i : Fin 16, sigmaSign i * sigmaSign i = 16 := by decide
  have hR : ∑ i : Fin 16, sigmaR i * sigmaR i = 16 := by
    unfold sigmaR
    exact_mod_cast hZ
  simpa [dot16] using hR

theorem dot16_ones_sigma : dot16 ones16 sigmaR = 0 := by
  unfold dot16 ones16
  simpa using sum_sigmaR

theorem dot16_ones_ones : dot16 ones16 ones16 = 16 := by
  unfold dot16 ones16
  simp

theorem dot16_projP_sigma (u : Fin 16 → ℝ) : dot16 (projP u) sigmaR = 0 := by
  have hterm : ∀ i : Fin 16,
      projP u i * sigmaR i = u i * sigmaR i - (dot16 u sigmaR / 16) * (sigmaR i * sigmaR i) := by
    intro i; unfold projP; ring
  change (∑ i, projP u i * sigmaR i) = 0
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hss : ∑ i : Fin 16, sigmaR i * sigmaR i = 16 := dot16_sigma_sigma
  rw [hss]
  change dot16 u sigmaR - dot16 u sigmaR / 16 * 16 = 0
  ring

theorem projP_idem (u : Fin 16 → ℝ) : projP (projP u) = projP u := by
  funext i
  show projP u i - dot16 (projP u) sigmaR / 16 * sigmaR i = projP u i
  rw [dot16_projP_sigma]
  ring

theorem projP_const (c : ℝ) : projP (fun _ : Fin 16 => c) = fun _ => c := by
  funext i
  unfold projP
  have hdot : dot16 (fun _ : Fin 16 => c) sigmaR = 0 := by
    unfold dot16
    calc ∑ j : Fin 16, c * sigmaR j = c * ∑ j : Fin 16, sigmaR j := by
          rw [Finset.mul_sum]
      _ = 0 := by rw [sum_sigmaR, mul_zero]
  rw [hdot]
  ring

theorem dot16_projP_ones (u : Fin 16 → ℝ) : dot16 (projP u) ones16 = dot16 u ones16 := by
  have hterm : ∀ i : Fin 16, projP u i * ones16 i = u i * ones16 i - (dot16 u sigmaR / 16) * sigmaR i := by
    intro i; unfold projP ones16; ring
  change ∑ i, projP u i * ones16 i = ∑ i, u i * ones16 i
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hsum : ∑ i : Fin 16, (dot16 u sigmaR / 16) * sigmaR i =
      (dot16 u sigmaR / 16) * ∑ i : Fin 16, sigmaR i := by rw [Finset.mul_sum]
  rw [hsum, sum_sigmaR, mul_zero, sub_zero]

theorem projP_shiftedPoint_eq (s : Fin 16 → ℤ) (x : ℝ) (i : Fin 16) :
    projP (shiftedPoint s x) i = projP (fun j : Fin 16 => (s j : ℝ)) i - x := by
  unfold projP shiftedPoint
  have hdot : dot16 (fun j : Fin 16 => (s j : ℝ) - x) sigmaR =
      dot16 (fun j : Fin 16 => (s j : ℝ)) sigmaR := by
    unfold dot16
    calc ∑ j : Fin 16, ((s j : ℝ) - x) * sigmaR j
        = ∑ j : Fin 16, ((s j : ℝ) * sigmaR j - x * sigmaR j) := by
          refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : Fin 16, (s j : ℝ) * sigmaR j - ∑ j : Fin 16, x * sigmaR j :=
          Finset.sum_sub_distrib _ _
      _ = ∑ j : Fin 16, (s j : ℝ) * sigmaR j - x * ∑ j : Fin 16, sigmaR j := by
          rw [Finset.mul_sum]
      _ = ∑ j : Fin 16, (s j : ℝ) * sigmaR j := by rw [sum_sigmaR, mul_zero, sub_zero]
  rw [hdot]
  ring

theorem projP_shiftedPoint (s : Fin 16 → ℤ) (x : ℝ) :
    projP (shiftedPoint s x) = fun i => projP (fun j : Fin 16 => (s j : ℝ)) i - x := by
  funext i
  exact projP_shiftedPoint_eq s x i

theorem projP_zero : projP (fun _ : Fin 16 => (0 : ℝ)) = fun _ => 0 := by
  simpa using projP_const 0

theorem dot16_projP_shiftedPoint (s : Fin 16 → ℤ) (x : ℝ) :
    dot16 (projP (shiftedPoint s x)) (projP (shiftedPoint s x)) =
      dot16 (projP (fun i : Fin 16 => (s i : ℝ))) (projP (fun i : Fin 16 => (s i : ℝ)))
        - 2 * x * (∑ i : Fin 16, (s i : ℝ)) + 16 * x ^ 2 := by
  rw [projP_shiftedPoint]
  unfold dot16
  have hterm : ∀ i : Fin 16,
      (projP (fun j : Fin 16 => (s j : ℝ)) i - x) *
          (projP (fun j : Fin 16 => (s j : ℝ)) i - x) =
        projP (fun j : Fin 16 => (s j : ℝ)) i * projP (fun j : Fin 16 => (s j : ℝ)) i
          - 2 * x * projP (fun j : Fin 16 => (s j : ℝ)) i + x ^ 2 := by
    intro i; ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsumproj : ∑ i : Fin 16, projP (fun j : Fin 16 => (s j : ℝ)) i =
      ∑ i : Fin 16, (s i : ℝ) := by
    have h := dot16_projP_ones (fun j : Fin 16 => (s j : ℝ))
    simpa [dot16, ones16] using h
  rw [hsumproj, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

theorem gaussNormal_nonneg (s : Fin 16 → ℤ) (X x : ℝ) : 0 ≤ gaussNormal s X x :=
  Real.exp_nonneg _

theorem gaussNormal_le_one (s : Fin 16 → ℤ) (X x : ℝ) (hX : 0 < X) :
    gaussNormal s X x ≤ 1 := by
  unfold gaussNormal
  rw [Real.exp_le_one_iff]
  have hpos : 0 ≤ Real.pi * dot16 (projP (shiftedPoint s x)) (projP (shiftedPoint s x)) / X ^ 2 := by
    have hnn : 0 ≤ dot16 (projP (shiftedPoint s x)) (projP (shiftedPoint s x)) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    positivity
  have hneg : -Real.pi * dot16 (projP (shiftedPoint s x)) (projP (shiftedPoint s x)) / X ^ 2 =
      -(Real.pi * dot16 (projP (shiftedPoint s x)) (projP (shiftedPoint s x)) / X ^ 2) := by ring
  rw [hneg]
  linarith

theorem gaussNormal_zero (X x : ℝ) :
    gaussNormal (fun _ : Fin 16 => (0 : ℤ)) X x =
      Real.exp (-Real.pi * (16 * x ^ 2) / X ^ 2) := by
  unfold gaussNormal
  have hdot : dot16 (fun _ : Fin 16 => -x) (fun _ : Fin 16 => -x) = 16 * x ^ 2 := by
    unfold dot16
    calc ∑ _i : Fin 16, (-x) * (-x) = ∑ _i : Fin 16, x ^ 2 := by
          refine Finset.sum_congr rfl fun i _ => by ring
      _ = 16 * x ^ 2 := by simp
  have hshift : shiftedPoint (fun _ : Fin 16 => (0 : ℤ)) x = fun _ : Fin 16 => -x := by
    funext i; simp [shiftedPoint]
  rw [hshift, projP_const, hdot]

theorem F_nonneg (h : FinMass) (X x : ℝ) (g : TrigPoly) (hX : 0 < X)
    (hg : NonnegCoeffs g) : 0 ≤ F h X x g := by
  unfold F
  refine mul_nonneg (zpow_pos hX _).le ?_
  refine Finset.sum_nonneg fun s _ => ?_
  exact mul_nonneg (mul_nonneg (hg _) (gaussNormal_nonneg s X x))
    (Finset.prod_nonneg fun i _ => h.nonneg _)

theorem F_le_bound (h : FinMass) (X x : ℝ) (g : TrigPoly) (hX : 0 < X) :
    F h X x g ≤ X ^ (-15 : ℤ) * ((∑ m ∈ g.supp, |g.coeff m|) *
      ∑ s ∈ piRange h, ∏ i : Fin 16, h.val (s i)) := by
  unfold F
  refine mul_le_mul_of_nonneg_left ?_ (zpow_pos hX _).le
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun s hs => ?_
  have hsumabs : 0 ≤ ∑ m ∈ g.supp, |g.coeff m| :=
    Finset.sum_nonneg fun m _ => abs_nonneg _
  have hgcoeff : g.coeff (-(sigmaDotZ s)) ≤ ∑ m ∈ g.supp, |g.coeff m| := by
    by_cases hmem : -(sigmaDotZ s) ∈ g.supp
    · exact le_trans (le_abs_self _)
        (Finset.single_le_sum (fun m _ => abs_nonneg (g.coeff m)) hmem)
    · rw [g.zero_of_not_mem _ hmem]
      exact hsumabs
  have hgauss : gaussNormal s X x ≤ 1 := gaussNormal_le_one s X x hX
  have hprod : 0 ≤ ∏ i : Fin 16, h.val (s i) :=
    Finset.prod_nonneg fun i _ => h.nonneg _
  have hstep : g.coeff (-(sigmaDotZ s)) * gaussNormal s X x * ∏ i : Fin 16, h.val (s i)
      ≤ (∑ m ∈ g.supp, |g.coeff m|) * 1 * ∏ i : Fin 16, h.val (s i) := by
    have h1 : g.coeff (-(sigmaDotZ s)) * gaussNormal s X x ≤
        (∑ m ∈ g.supp, |g.coeff m|) * 1 :=
      mul_le_mul hgcoeff hgauss (gaussNormal_nonneg s X x) hsumabs
    exact mul_le_mul_of_nonneg_right h1 hprod
  have hstep' : g.coeff (-(sigmaDotZ s)) * gaussNormal s X x * ∏ i : Fin 16, h.val (s i)
      ≤ (∑ m ∈ g.supp, |g.coeff m|) * ∏ i : Fin 16, h.val (s i) := by
    simpa using hstep
  exact hstep'

theorem bddAbove_F (h : FinMass) (X : ℝ) (g : TrigPoly) (hX : 0 < X) :
    BddAbove (Set.range fun x : ℝ => F h X x g) :=
  ⟨_, fun y hy => by
    rcases hy with ⟨x, rfl⟩
    exact F_le_bound h X x g hX⟩

theorem F_le_B (h : FinMass) (X : ℝ) (g : TrigPoly) (hX : 0 < X) (x : ℝ) :
    F h X x g ≤ B h X g :=
  le_ciSup (bddAbove_F h X g hX) x

theorem B_nonneg (h : FinMass) (X : ℝ) (g : TrigPoly) (hX : 0 < X) (hg : NonnegCoeffs g) :
    0 ≤ B h X g :=
  le_trans (F_nonneg h X 0 g hX hg) (F_le_B h X g hX 0)

/-- The terminal mass `h_n = 2^v δ₀`. -/
def terminalMass (v : ℝ) : FinMass :=
  diracMass (2 ^ v) (by positivity)

/-! ## The terminal identity (14) -/

theorem piRange_dirac (c : ℝ) (hc : 0 ≤ c) :
    piRange (diracMass c hc) = {fun _ : Fin 16 => (0 : ℤ)} := by
  unfold piRange
  ext s
  rw [Finset.mem_singleton]
  simp only [Fintype.mem_piFinset, Finset.mem_Icc, Finset.singleton_subset_iff]
  constructor
  · intro h
    funext i
    have hb : ((diracMass c hc).bound : ℤ) = 0 := by simp [diracMass]
    have hi := h i
    omega
  · rintro rfl i
    simp

theorem prod_dirac_val (c : ℝ) (hc : 0 ≤ c) (s : Fin 16 → ℤ) :
    (∏ i : Fin 16, (diracMass c hc).val (s i)) =
      if ∀ i, s i = 0 then c ^ 16 else 0 := by
  by_cases hall : ∀ i, s i = 0
  · rw [if_pos hall]
    have hfun : (fun i : Fin 16 => (diracMass c hc).val (s i)) = fun _ => c := by
      funext i
      simp [diracMass, hall i]
    rw [hfun]
    simp
  · rw [if_neg hall]
    push_neg at hall
    rcases hall with ⟨i, hi⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [diracMass, hi])

theorem F_dirac (c : ℝ) (hc : 0 ≤ c) (X x : ℝ) (g : TrigPoly) :
    F (diracMass c hc) X x g =
      X ^ (-15 : ℤ) * g.coeff 0 * Real.exp (-Real.pi * (16 * x ^ 2) / X ^ 2) * c ^ 16 := by
  unfold F
  rw [piRange_dirac c hc, Finset.sum_singleton]
  have hdot : sigmaDotZ (fun _ : Fin 16 => (0 : ℤ)) = 0 := by
    simp [sigmaDotZ]
  have hprod : (∏ i : Fin 16, (diracMass c hc).val ((fun _ : Fin 16 => (0 : ℤ)) i)) = c ^ 16 := by
    simp [diracMass]
  rw [hdot, hprod, gaussNormal_zero]
  norm_num
  ring_nf

theorem B_dirac (c : ℝ) (hc : 0 ≤ c) (X : ℝ) (g : TrigPoly) (hX : 0 < X)
    (hg0 : 0 ≤ g.coeff 0) :
    B (diracMass c hc) X g =
      X ^ (-15 : ℤ) * g.coeff 0 * Real.exp (-Real.pi * (16 * 0 ^ 2) / X ^ 2) * c ^ 16 := by
  have hx2 : ∀ x : ℝ, Real.exp (-Real.pi * (16 * x ^ 2) / X ^ 2) ≤ 1 := by
    intro x
    rw [Real.exp_le_one_iff]
    have hpos : 0 ≤ Real.pi * (16 * x ^ 2) / X ^ 2 := by positivity
    have hneg : -Real.pi * (16 * x ^ 2) / X ^ 2 =
        -(Real.pi * (16 * x ^ 2) / X ^ 2) := by ring
    rw [hneg]
    linarith
  have h0 : Real.exp (-Real.pi * (16 * (0 : ℝ) ^ 2) / X ^ 2) = 1 := by
    have hz : -Real.pi * (16 * (0 : ℝ) ^ 2) / X ^ 2 = 0 := by simp
    rw [hz, Real.exp_zero]
  have hsup : B (diracMass c hc) X g = F (diracMass c hc) X 0 g := by
    unfold B
    apply le_antisymm
    · refine ciSup_le fun x => ?_
      rw [F_dirac c hc X x g]
      rw [F_dirac c hc X 0 g, h0, mul_one]
      have hA : 0 ≤ X ^ (-15 : ℤ) * g.coeff 0 := by positivity
      have hc16 : 0 ≤ c ^ 16 := by positivity
      have h1 : X ^ (-15 : ℤ) * g.coeff 0 * Real.exp (-Real.pi * (16 * x ^ 2) / X ^ 2) ≤
          X ^ (-15 : ℤ) * g.coeff 0 := by
        simpa using mul_le_mul_of_nonneg_left (hx2 x) hA
      exact mul_le_mul_of_nonneg_right h1 hc16
    · exact F_le_B (diracMass c hc) X g hX 0
  rw [hsup]
  exact F_dirac c hc X 0 g

/-- The terminal identity (14): at the terminal time `n = ⌈v⌉`,
`B(n,g) = 2^{16v-15n} ∫ g`, and since `v ≤ n` this is at most `2^n ∫ g`. -/
theorem terminal_identity (v : ℝ) (hv : 0 ≤ v) (g : TrigPoly) (hg0 : 0 ≤ g.coeff 0) :
    B (terminalMass v) (2 ^ Nat.ceil v) g =
      ((2 : ℝ) ^ v) ^ 16 * ((2 : ℝ) ^ Nat.ceil v) ^ (-15 : ℤ) * g.coeff 0 := by
  have hX : 0 < (2 : ℝ) ^ Nat.ceil v := by positivity
  have h := B_dirac (2 ^ v) (by positivity) ((2 : ℝ) ^ Nat.ceil v) g hX hg0
  unfold terminalMass
  rw [h]
  have hz : -Real.pi * (16 * (0 : ℝ) ^ 2) / ((2 : ℝ) ^ Nat.ceil v) ^ 2 = 0 := by simp
  rw [hz, Real.exp_zero, mul_one]
  ring

theorem terminal_bound (v : ℝ) (hv : 0 ≤ v) (g : TrigPoly) (hg0 : 0 ≤ g.coeff 0) :
    B (terminalMass v) (2 ^ Nat.ceil v) g ≤ (2 : ℝ) ^ Nat.ceil v * g.coeff 0 := by
  rw [terminal_identity v hv g hg0]
  set n := Nat.ceil v
  have hvn : v ≤ (n : ℝ) := Nat.le_ceil v
  have hpow' : (2 : ℝ) ^ v ≤ (2 : ℝ) ^ (n : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hvn
  have hpow : (2 : ℝ) ^ v ≤ (2 : ℝ) ^ n := by
    rw [← Real.rpow_natCast (2 : ℝ) n]
    exact hpow'
  have hpow16 : ((2 : ℝ) ^ v) ^ 16 ≤ ((2 : ℝ) ^ n) ^ 16 := by
    exact pow_le_pow_left₀ (by positivity) hpow 16
  have hXpos : 0 < (2 : ℝ) ^ n := by positivity
  have hprod : (((2 : ℝ) ^ n) ^ (-15 : ℤ)) * ((2 : ℝ) ^ n) ^ (16 : ℤ) = (2 : ℝ) ^ n := by
    have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
    calc (((2 : ℝ) ^ n) ^ (-15 : ℤ)) * ((2 : ℝ) ^ n) ^ (16 : ℤ)
        = ((2 : ℝ) ^ n) ^ ((-15 : ℤ) + (16 : ℤ)) := by
          rw [← zpow_add₀ hne]
      _ = ((2 : ℝ) ^ n) ^ (1 : ℤ) := by norm_num
      _ = (2 : ℝ) ^ n := zpow_one _
  have hpow16z : ((2 : ℝ) ^ v) ^ (16 : ℤ) ≤ ((2 : ℝ) ^ n) ^ (16 : ℤ) := by
    rw [show ((2 : ℝ) ^ v) ^ (16 : ℤ) = ((2 : ℝ) ^ v) ^ 16 by norm_num,
        show ((2 : ℝ) ^ n) ^ (16 : ℤ) = ((2 : ℝ) ^ n) ^ 16 by norm_num]
    exact hpow16
  calc ((2 : ℝ) ^ v) ^ 16 * ((2 : ℝ) ^ n) ^ (-15 : ℤ) * g.coeff 0
      = (((2 : ℝ) ^ v) ^ (16 : ℤ)) *
          (((2 : ℝ) ^ n) ^ (-15 : ℤ) * g.coeff 0) := by
        rw [show ((2 : ℝ) ^ v) ^ 16 = ((2 : ℝ) ^ v) ^ (16 : ℤ) by norm_num]
        ring
    _ ≤ (((2 : ℝ) ^ n) ^ (16 : ℤ)) *
          (((2 : ℝ) ^ n) ^ (-15 : ℤ) * g.coeff 0) := by
        refine mul_le_mul_of_nonneg_right hpow16z ?_
        positivity
    _ = (((2 : ℝ) ^ n) ^ (-15 : ℤ)) * ((2 : ℝ) ^ n) ^ (16 : ℤ) * g.coeff 0 := by ring
    _ = (2 : ℝ) ^ n * g.coeff 0 := by rw [hprod]

/-! ## The phase costs `Λ` and `Λ_*` -/

/-- Distance from a real number to the nearest integer. -/
def distToInt (x : ℝ) : ℝ := |x - (round x : ℝ)|

theorem distToInt_nonneg (x : ℝ) : 0 ≤ distToInt x := abs_nonneg _

/-- The squared-distance cost on `2^{-j}/8 ≤ |θ| ≤ 4·2^{-j}` from the labels
of the set `S` with weights in `[2^j, 2^b)`.  It is defined to be zero when
`j < 0` or `j ≥ b`. -/
def LambdaSet (S : Finset (ℕ × ℕ)) (j b : ℤ) : ℝ :=
  if j < 0 ∨ b ≤ j then 0 else
    sInf { t : ℝ | ∃ θ : ℝ,
      (2 : ℝ) ^ (-j) / 8 ≤ |θ| ∧ |θ| ≤ 4 * (2 : ℝ) ^ (-j) ∧
      t = ∑ p ∈ S.filter (fun p =>
            (2 : ℝ) ^ j ≤ (labelWeight p : ℝ) ∧ (labelWeight p : ℝ) < (2 : ℝ) ^ b),
          distToInt ((labelWeight p : ℝ) * θ) ^ 2 }

/-- The cost `Λ_*(s,b)` used in (15), for the truncated angle range
`2^{-s}/32 ≤ |θ| ≤ min(4·2^{-s}, 1/2)`. -/
def LambdaStarSet (S : Finset (ℕ × ℕ)) (s b : ℤ) : ℝ :=
  if s < 0 ∨ b ≤ s then 0 else
    sInf { t : ℝ | ∃ θ : ℝ,
      (2 : ℝ) ^ (-s) / 32 ≤ |θ| ∧ |θ| ≤ min (4 * (2 : ℝ) ^ (-s)) (1 / 2) ∧
      t = ∑ p ∈ S.filter (fun p =>
            (2 : ℝ) ^ s ≤ (labelWeight p : ℝ) ∧ (labelWeight p : ℝ) < (2 : ℝ) ^ b),
          distToInt ((labelWeight p : ℝ) * θ) ^ 2 }

/-! ## The annular decomposition of §22.5 -/

/-- The smooth cutoff function `χ₀ : ℝ → [0,1]` satisfying the requirements of §22.5. -/
structure CutoffData where
  chi0 : ℝ → ℝ
  contDiff : ContDiff ℝ ⊤ chi0
  even : Function.Even chi0
  range : ∀ x, 0 ≤ chi0 x ∧ chi0 x ≤ 1
  support : ∀ x, chi0 x ≠ 0 → |x| ≤ 1 / 4
  one_on : ∀ x, |x| ≤ 1 / 8 → chi0 x = 1

/-- The annular cutoff `Ψ_s(θ) = χ₀(2^s θ) - χ₀(2^{s+1} θ)`. -/
def Psi (χ : CutoffData) (s : ℕ) (θ : ℝ) : ℝ :=
  χ.chi0 ((2 : ℝ) ^ s * θ) - χ.chi0 ((2 : ℝ) ^ (s + 1) * θ)

/-- The outer cutoff `Ψ_out(θ) = 1 - χ₀(θ)`. -/
def PsiOut (χ : CutoffData) (θ : ℝ) : ℝ := 1 - χ.chi0 θ

/-- The circle integral `∫_{-1/2}^{1/2}` of a continuous function. -/
def circleIntegral (f : ℝ → ℂ) : ℂ := ∫ θ in (-1 / 2 : ℝ)..(1 / 2), f θ

/-- The annular coefficient `D_s(v)` of §22.5. -/
def Dfun (D : Finset ℕ) (del : Finset (ℕ × ℕ)) (χ : CutoffData) (s : ℕ) (v : ℝ) : ℝ :=
  let n := Nat.ceil v
  2 ^ v * sSup { t : ℝ | ∃ x : ℤ,
    t = ‖circleIntegral (fun θ =>
      ((Psi χ s θ : ℝ) : ℂ) * fourierMass (windowMass D del 0 n) θ * e (-(x : ℝ) * θ))‖ }

/-- The outer coefficient `D_out(v)`. -/
def Dout (D : Finset ℕ) (del : Finset (ℕ × ℕ)) (χ : CutoffData) (v : ℝ) : ℝ :=
  let n := Nat.ceil v
  2 ^ v * sSup { t : ℝ | ∃ x : ℤ,
    t = ‖circleIntegral (fun θ =>
      ((PsiOut χ θ : ℝ) : ℂ) * fourierMass (windowMass D del 0 n) θ * e (-(x : ℝ) * θ))‖ }

end Erdos124.Paper.Normal
