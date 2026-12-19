import Erdos124.Propagation

/-!
# Section 27 of `paper/Powers.tex`: from analytic tail bounds to a single cap

This file formalises the deterministic part of §27 together with the Fourier
objects used in the transfer statement.  The analytic inputs of §§27.1--27.3
(the lattice inversion tail bound, the equidistribution of the orbit `z(v)`,
the double-fixed Matveev bound controlling future surplus, and the low
frequency approximation `P̂_Y(t/Y) = μ̂_{z(v)}(t) + o(1)`) are collected in the
hypotheses of `Sec27Data`.  The lemmas below prove the actual transfer:
positivity of the window law below `Y = 2^N` gives the prefix cover, the
future-surplus lower bound gives the propagation margin, and
`singleCapCover_of_sec27Data` assembles them into `SingleCapCover D k`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

open Filter
open scoped Pointwise BigOperators

noncomputable section

namespace Erdos124
namespace Paper
namespace Transfer

/-! ## The single cap interface -/

/-- The single-cap certificate of §27.4. -/
def SingleCapCover (D : Finset ℕ) (k : ℕ) : Prop :=
  ∃ (E Y : ℕ),
    (∀ n, E ≤ n → n + E ≤ ∑ q ∈ labelsBelow D k Y, labelWeight q →
      ∃ u ⊆ labelsBelow D k Y, ∑ q ∈ u, labelWeight q = n) ∧
    (∀ M : ℕ, Y ≤ M → ∀ p ∈ labelsBelow D k (M + 1), Y ≤ labelWeight p →
      labelWeight p + 2 * E ≤
        (∑ q ∈ (labelsBelow D k (M + 1)).filter
          (fun q ↦ labelWeight q < labelWeight p), labelWeight q) + 1)

/-- A single cap cover implies eventual representability.  The nonempty and
size hypotheses exclude the degenerate empty/singleton rows. -/
theorem eventually_of_single_cap_cover {D : Finset ℕ} {k : ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hDne : D.Nonempty) (h : SingleCapCover D k) :
    ∀ᶠ n in atTop, n ∈ ∑ d ∈ D, sumsOfDistinctPowers d k := by
  obtain ⟨E, Y, hcover, hmargin⟩ := h
  exact eventually_of_cap_cover (fun d hd ↦ by have := hD d hd; omega) hDne k E Y
    hcover hmargin

/-! ## Window labels and the fair law of §27.1 -/

/-- Number of subsets of `L` with total weight `s`. -/
def subsetSumCount (L : Finset (ℕ × ℕ)) (s : ℤ) : ℕ :=
  (L.powerset.filter (fun u ↦ ((∑ p ∈ u, labelWeight p : ℕ) : ℤ) = s)).card

/-- Total weight of a finite label set. -/
def totalWeight (L : Finset (ℕ × ℕ)) : ℕ := ∑ p ∈ L, labelWeight p

/-- The fair-bit law of the subset sums of `L`. -/
def fairMass (L : Finset (ℕ × ℕ)) (s : ℤ) : ℝ :=
  (subsetSumCount L s : ℝ) / (2 : ℝ) ^ L.card

theorem fairMass_nonneg (L : Finset (ℕ × ℕ)) (s : ℤ) : 0 ≤ fairMass L s := by
  unfold fairMass
  positivity

theorem subsetSumCount_pos_of_fairMass_pos {L : Finset (ℕ × ℕ)} {s : ℤ}
    (h : 0 < fairMass L s) : 0 < subsetSumCount L s := by
  by_contra hc
  have h0 : subsetSumCount L s = 0 := Nat.eq_zero_of_not_pos hc
  simp [fairMass, h0] at h

theorem exists_subset_of_fairMass_pos {L : Finset (ℕ × ℕ)} {s : ℤ}
    (h : 0 < fairMass L s) :
    ∃ u ⊆ L, ((∑ p ∈ u, labelWeight p : ℕ) : ℤ) = s := by
  have hc := subsetSumCount_pos_of_fairMass_pos h
  unfold subsetSumCount at hc
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hc
  rw [Finset.mem_filter] at hu
  exact ⟨u, Finset.mem_powerset.mp hu.1, hu.2⟩

/-! ## The annuli and Fourier coefficients of §27.1 -/

/-- The character `e(x) = exp(2π i x)`. -/
def e (x : ℝ) : ℂ := Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

/-- The Fourier transform of the fair window law of labels below `2^n`. -/
def fairFourier (D : Finset ℕ) (k n : ℕ) (θ : ℝ) : ℂ :=
  let L := labelsBelow D k (2 ^ n)
  ∑ s ∈ Finset.Icc (0 : ℤ) (totalWeight L : ℤ),
    ((fairMass L s : ℝ) : ℂ) * e ((s : ℝ) * θ)

/-- The real even smooth cutoff of §22.5/§27. -/
structure CutoffData where
  chi0 : ℝ → ℝ
  contDiff : ContDiff ℝ ⊤ chi0
  even : Function.Even chi0
  range : ∀ x, 0 ≤ chi0 x ∧ chi0 x ≤ 1
  support : ∀ x, chi0 x ≠ 0 → |x| ≤ 1 / 4
  one_on : ∀ x, |x| ≤ 1 / 8 → chi0 x = 1

/-- `Ψ_s(θ) = χ(2^s θ) - χ(2^{s+1} θ)`. -/
def Psi (χ : CutoffData) (s : ℕ) (θ : ℝ) : ℝ :=
  χ.chi0 ((2 : ℝ) ^ s * θ) - χ.chi0 ((2 : ℝ) ^ (s + 1) * θ)

/-- The outer multiplier `1 - χ`. -/
def PsiOut (χ : CutoffData) (θ : ℝ) : ℝ := 1 - χ.chi0 θ

/-- Circle integral over `[-1/2, 1/2]`. -/
def circleIntegral (f : ℝ → ℂ) : ℂ := ∫ θ in (-1 / 2 : ℝ)..(1 / 2), f θ

/-- `D_v(g) = Y sup_m |∫ g(θ) P̂_Y(θ) e(-m θ) dθ|` with `Y = 2^v`. -/
def Dv (D : Finset ℕ) (k : ℕ) (χ : CutoffData) (s : ℕ) (v : ℝ) : ℝ :=
  let n := Nat.ceil v
  (2 : ℝ) ^ v * sSup { t : ℝ | ∃ m : ℤ,
    t = ‖circleIntegral (fun θ ↦
      ((Psi χ s θ : ℝ) : ℂ) * fairFourier D k n θ * e (-(m : ℝ) * θ))‖ }

/-- The outer term `D_v(1 - χ)`. -/
def Dout (D : Finset ℕ) (k : ℕ) (χ : CutoffData) (v : ℝ) : ℝ :=
  let n := Nat.ceil v
  (2 : ℝ) ^ v * sSup { t : ℝ | ∃ m : ℤ,
    t = ‖circleIntegral (fun θ ↦
      ((PsiOut χ θ : ℝ) : ℂ) * fairFourier D k n θ * e (-(m : ℝ) * θ))‖ }

/-- The budget `T(v,M)` of (2) in §27.1. -/
def Tbudget (D : Finset ℕ) (k : ℕ) (χ : CutoffData) (v : ℝ) (M : ℕ) : ℝ :=
  let n := Nat.ceil v
  Dout D k χ v +
    ∑ s ∈ (if M ≤ n then Finset.range (n - M + 1) else ∅), Dv D k χ s v

/-- The lattice inversion tail bound (1) of §27.1, stated for real `v` in the
dyadic block `[N, 2N]`. -/
def TailBound (D : Finset ℕ) (k : ℕ) (χ : CutoffData) : Prop :=
  ∀ ε > 0, ∀ η > 0, ∃ M0 : ℕ, ∀ M ≥ M0, ∀ᶠ N : ℕ in atTop,
    (MeasureTheory.volume
      { v : ℝ | v ∈ Set.Icc (N : ℝ) (2 * (N : ℝ)) ∧ Tbudget D k χ v M > ε }).toReal /
        (N : ℝ) < η

/-- Telescoping of the cutoff multipliers used in §27.4. -/
theorem telescoping_cutoff (χ : CutoffData) {n M : ℕ} (hMN : M ≤ n) (θ : ℝ) :
    (1 - χ.chi0 θ) +
        (∑ s ∈ Finset.range (n - M + 1), Psi χ s θ) +
        χ.chi0 ((2 : ℝ) ^ (n - M + 1) * θ) = 1 := by
  induction n with
  | zero =>
    have hM0 : M = 0 := by omega
    subst hM0
    simp [Psi]
  | succ n ih =>
    rcases Nat.lt_or_ge M (n + 1) with hlt | hge
    · have hMn : M ≤ n := by omega
      have hrange : n + 1 - M + 1 = (n - M + 1) + 1 := by omega
      rw [hrange, Finset.sum_range_succ]
      have hstep := ih hMn
      simp only [Psi] at hstep ⊢
      have hpow : (2 : ℝ) ^ (n - M + 1 + 1) = (2 : ℝ) ^ (n - M + 1) * 2 := by
        rw [pow_succ]
      rw [hpow]
      have hpow2 : (2 : ℝ) ^ (n + 1) = (2 : ℝ) ^ n * 2 := by rw [pow_succ]
      -- expand and use the induction identity
      linarith
    · have hMeq : M = n + 1 := by omega
      subst hMeq
      have hsub : n + 1 - (n + 1) = 0 := by omega
      rw [hsub]
      simp [Psi]

/-! ## From positivity below the cap to integer coverage -/

/-- The prefix coverage property of §27.4. -/
def PrefixCover (D : Finset ℕ) (k : ℕ) (N E : ℕ) : Prop :=
  ∀ n, E ≤ n → n + E ≤ ∑ q ∈ labelsBelow D k (2 ^ N), labelWeight q →
    ∃ u ⊆ labelsBelow D k (2 ^ N), ∑ q ∈ u, labelWeight q = n

/-- The propagation margin for every retained label above the cap. -/
def FutureMargin (D : Finset ℕ) (k : ℕ) (N E : ℕ) : Prop :=
  ∀ M : ℕ, 2 ^ N ≤ M → ∀ p ∈ labelsBelow D k (M + 1), 2 ^ N ≤ labelWeight p →
    labelWeight p + 2 * E ≤
      (∑ q ∈ (labelsBelow D k (M + 1)).filter
        (fun q ↦ labelWeight q < labelWeight p), labelWeight q) + 1

/-- Prefix capacity strictly below a label of weight `w`. -/
def prefixCapacity (D : Finset ℕ) (k M : ℕ) (w : ℕ) : ℕ :=
  ∑ q ∈ (labelsBelow D k (M + 1)).filter (fun q ↦ labelWeight q < w), labelWeight q

theorem prefixCover_of_mass_pos {D : Finset ℕ} {k N E : ℕ}
    (h : ∀ m : ℕ, E ≤ m → m + E ≤ ∑ q ∈ labelsBelow D k (2 ^ N), labelWeight q →
      0 < fairMass (labelsBelow D k (2 ^ N)) (m : ℤ)) : PrefixCover D k N E := by
  intro n hnE hnC
  obtain ⟨u, hu, hsum⟩ := exists_subset_of_fairMass_pos (h n hnE hnC)
  exact ⟨u, hu, by exact_mod_cast hsum⟩

theorem futureMargin_of_surplus {D : Finset ℕ} {k N E : ℕ} {δ : ℝ}
    (hδ : 0 < δ) (hE : E = Nat.ceil (2 * δ * (2 : ℝ) ^ N))
    (hδY : 1 ≤ 2 * δ * (2 : ℝ) ^ N)
    (hsurplus : ∀ M : ℕ, 2 ^ N ≤ M → ∀ p ∈ labelsBelow D k (M + 1),
      2 ^ N ≤ labelWeight p →
      8 * δ * (2 : ℝ) ^ N ≤
        (prefixCapacity D k M (labelWeight p) : ℝ) - (labelWeight p : ℝ) + 1) :
    FutureMargin D k N E := by
  intro M hM p hp hwp
  have hs := hsurplus M hM p hp hwp
  set Y : ℝ := (2 : ℝ) ^ N
  have hYpos : 0 < Y := by positivity
  have hceil : (E : ℝ) ≤ 2 * δ * Y + 1 := by
    have h1 : (E : ℝ) = (Nat.ceil (2 * δ * Y) : ℝ) := by rw [hE]
    have h2 : (Nat.ceil (2 * δ * Y) : ℝ) < 2 * δ * Y + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have h2E : 2 * (E : ℝ) ≤ 8 * δ * Y := by
    have h3 : 4 * δ * Y ≥ 2 := by linarith
    nlinarith
  have hreal : (labelWeight p : ℝ) + 2 * (E : ℝ) ≤
      (prefixCapacity D k M (labelWeight p) : ℝ) + 1 := by
    have h4 : (labelWeight p : ℝ) + 8 * δ * Y ≤
        (prefixCapacity D k M (labelWeight p) : ℝ) + 1 := by linarith
    linarith
  exact_mod_cast hreal

/-- Assembling prefix coverage and the future margin gives a single cap. -/
theorem singleCapCover_of_prefix_margin {D : Finset ℕ} {k N E : ℕ}
    (hP : PrefixCover D k N E) (hM : FutureMargin D k N E) :
    SingleCapCover D k :=
  ⟨E, 2 ^ N, hP, hM⟩

/-! ## §27.4: analytic data and the transfer theorem -/

/-- The analytic output of the Fourier inversion at the selected scale `N`:
the window law has positive mass at every integer in the covered cap range. -/
structure PrefixData (D : Finset ℕ) (k N E : ℕ) where
  mass : ℤ → ℝ
  hsubset : ∀ m : ℤ, 0 < mass m →
    ∃ u ⊆ labelsBelow D k (2 ^ N), ((∑ p ∈ u, labelWeight p : ℕ) : ℤ) = m
  hpos : ∀ m : ℕ, E ≤ m → m + E ≤ ∑ q ∈ labelsBelow D k (2 ^ N), labelWeight q →
    0 < mass m

/-- The hypothesis bundle produced by §§27.1--27.3 at a chosen scale `N = v`
and edge `E = ⌈2δ 2^N⌉`.  The fields `prefix.hpos` and `hsurplus` are the
conclusions of the smooth inversion and future-surplus estimates; the lemmas
of this file turn them into `SingleCapCover`. -/
structure Sec27Data (D : Finset ℕ) (k : ℕ) where
  hD : ∀ d ∈ D, 3 ≤ d
  hDne : D.Nonempty
  N : ℕ
  E : ℕ
  δ : ℝ
  hδ : 0 < δ
  hE : E = Nat.ceil (2 * δ * (2 : ℝ) ^ N)
  hδY : 1 ≤ 2 * δ * (2 : ℝ) ^ N
  pref : PrefixData D k N E
  hsurplus : ∀ M : ℕ, 2 ^ N ≤ M → ∀ p ∈ labelsBelow D k (M + 1),
    2 ^ N ≤ labelWeight p →
    8 * δ * (2 : ℝ) ^ N ≤
      (prefixCapacity D k M (labelWeight p) : ℝ) - (labelWeight p : ℝ) + 1

theorem prefixCover_of_prefixData {D : Finset ℕ} {k N E : ℕ}
    (pd : PrefixData D k N E) : PrefixCover D k N E := by
  intro n hnE hnC
  obtain ⟨u, hu, hsum⟩ := pd.hsubset (n : ℤ) (pd.hpos n hnE hnC)
  exact ⟨u, hu, by exact_mod_cast hsum⟩

theorem singleCapCover_of_sec27Data {D : Finset ℕ} {k : ℕ}
    (data : Sec27Data D k) : SingleCapCover D k := by
  have hP : PrefixCover D k data.N data.E :=
    prefixCover_of_prefixData data.pref
  have hM : FutureMargin D k data.N data.E := by
    apply futureMargin_of_surplus data.hδ data.hE data.hδY data.hsurplus
  exact singleCapCover_of_prefix_margin hP hM

/-- `PrefixData` obtained from the fair window law via Fourier inversion.  The
only hypothesis is positivity of the fair mass on the covered interval. -/
def fairPrefixData {D : Finset ℕ} {k N E : ℕ}
    (hpos : ∀ m : ℕ, E ≤ m → m + E ≤ ∑ q ∈ labelsBelow D k (2 ^ N), labelWeight q →
      0 < fairMass (labelsBelow D k (2 ^ N)) (m : ℤ)) :
    PrefixData D k N E where
  mass := fun s ↦ fairMass (labelsBelow D k (2 ^ N)) s
  hsubset := fun s hs ↦ by simpa using exists_subset_of_fairMass_pos (s := s) hs
  hpos := hpos

/-- Combining the fair-law inversion input, the future-surplus bound, and the
edge choice gives `SingleCapCover D k`. -/
theorem singleCapCover_of_fair_data {D : Finset ℕ} {k : ℕ}
    (hD : ∀ d ∈ D, 3 ≤ d) (hDne : D.Nonempty) (N E : ℕ) (δ : ℝ)
    (hδ : 0 < δ) (hE : E = Nat.ceil (2 * δ * (2 : ℝ) ^ N))
    (hδY : 1 ≤ 2 * δ * (2 : ℝ) ^ N)
    (hpos : ∀ m : ℕ, E ≤ m → m + E ≤ ∑ q ∈ labelsBelow D k (2 ^ N), labelWeight q →
      0 < fairMass (labelsBelow D k (2 ^ N)) (m : ℤ))
    (hsurplus : ∀ M : ℕ, 2 ^ N ≤ M → ∀ p ∈ labelsBelow D k (M + 1),
      2 ^ N ≤ labelWeight p →
      8 * δ * (2 : ℝ) ^ N ≤
        (prefixCapacity D k M (labelWeight p) : ℝ) - (labelWeight p : ℝ) + 1) :
    SingleCapCover D k :=
  singleCapCover_of_sec27Data
    { hD := hD, hDne := hDne, N := N, E := E, δ := δ, hδ := hδ,
      hE := hE, hδY := hδY, pref := fairPrefixData hpos, hsurplus := hsurplus }

end Transfer
end Paper
end Erdos124
