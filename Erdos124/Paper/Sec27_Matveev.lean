import Erdos124.Paper.Sec27_Surplus
import Erdos124.Paper.Sec27_PrimIndep

/-!
# Section 27: the surplus hypothesis, unconditionally

`Sec27_Surplus` proves the future-surplus hypothesis of `Sec27Data` from a
logarithmic-form input `TwoLogOn S C` on a finite set `S` of primitive bases.
This file discharges that input from Matveev's theorem and removes the
hypothesis:

* `primRoots D` — the finite set of primitive roots of the elements of `D`;
* `mem_primRoots` — every primitive root of an element of `D` belongs to it;
* `exists_two_log_on` — for every finite `S` there is `C > 0` with
  `TwoLogOn S C`, obtained by taking the largest of the finitely many constants
  supplied by `Erdos124.External.two_log_lower_bound`;
* `hsurplus_of_matveev` — **the future-surplus hypothesis for every valid `D`,
  with no additional hypothesis.**

The only non-elementary input is Matveev's theorem for two multiplicatively
independent integers, imported from `Erdos124.External.MatveevBridge`.

Nothing here uses `sorry`, `admit`, a custom axiom or `native_decide`.
-/

namespace Erdos124.Paper.Matveev

open Erdos124.Paper.Surplus
open Erdos124.Paper.PrimIndep

/-- The finite set of primitive roots of the elements of `D`. -/
noncomputable def primRoots (D : Finset ℕ) : Finset ℕ :=
  D.image (fun d => if h : 2 ≤ d then Classical.choose (exists_prim_root h) else 0)

/-- Every primitive root of an element of `D` lies in `primRoots D`; this uses
the uniqueness of the primitive root. -/
theorem mem_primRoots {D : Finset ℕ} {d b e : ℕ} (hd : d ∈ D) (hd2 : 2 ≤ d)
    (hb : IsPrim b) (he : 1 ≤ e) (hde : d = b ^ e) : b ∈ primRoots D := by
  unfold primRoots
  rw [Finset.mem_image]
  refine ⟨d, hd, ?_⟩
  rw [dif_pos hd2]
  obtain ⟨f, hc, hf, hdf⟩ := Classical.choose_spec (exists_prim_root hd2)
  have hbe : b ^ e = (Classical.choose (exists_prim_root hd2)) ^ f :=
    hde.symm.trans hdf
  exact (prim_root_unique hb hc he hf hbe).symm

open Classical in
/-- The constant supplied by `two_log_lower_bound` for the pair `p`, or `0`
when the pair is not multiplicatively independent. -/
noncomputable def matveevConst (p : ℕ × ℕ) : ℝ :=
  if h : 2 ≤ p.1 ∧ 2 ≤ p.2 ∧ External.MultiplicativelyIndependent p.1 p.2 then
    Classical.choose (External.two_log_lower_bound p.1 p.2 h.1 h.2.1 h.2.2)
  else 0

/-- **Uniform logarithmic-form bound on a finite set of bases.**
For every finite `S` there is `C > 0` such that `TwoLogOn S C` holds. -/
theorem exists_two_log_on (S : Finset ℕ) : ∃ C : ℝ, 0 < C ∧ TwoLogOn S C := by
  classical
  let P : Finset (ℕ × ℕ) := (S ×ˢ S).filter (fun p => p.1 ≠ p.2)
  by_cases hP : P.Nonempty
  · obtain ⟨p₀, _, hmax⟩ := Finset.exists_max_image P matveevConst hP
    refine ⟨max (matveevConst p₀) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
    intro a b haS hbS ha hb hne p q M hpq hpm hqm
    have hpP : (a, b) ∈ P := by
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨haS, hbS⟩, hne⟩
    have hle : matveevConst (a, b) ≤ matveevConst p₀ := hmax (a, b) hpP
    have hcond : 2 ≤ a ∧ 2 ≤ b ∧ External.MultiplicativelyIndependent a b :=
      ⟨ha.1, hb.1, mulIndep_of_isPrim ha hb hne⟩
    have hf : matveevConst (a, b) =
        Classical.choose (External.two_log_lower_bound a b ha.1 hb.1
          (mulIndep_of_isPrim ha hb hne)) := by
      unfold matveevConst
      exact dif_pos hcond
    obtain ⟨_, hbound⟩ := Classical.choose_spec
      (External.two_log_lower_bound a b ha.1 hb.1 (mulIndep_of_isPrim ha hb hne))
    have hmono : (2 + (M : ℝ)) ^ (-(max (matveevConst p₀) 1)) ≤
        (2 + (M : ℝ)) ^ (-(matveevConst (a, b))) := by
      apply Real.rpow_le_rpow_of_exponent_le
      · have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
        linarith
      · linarith [le_max_left (matveevConst p₀) 1]
    rw [hf] at hmono
    exact le_trans hmono (hbound p q M hpq hpm hqm).1
  · refine ⟨1, zero_lt_one, ?_⟩
    intro a b haS hbS ha hb hne p q M hpq hpm hqm
    exfalso
    have hpP : (a, b) ∈ P := by
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨haS, hbS⟩, hne⟩
    exact hP ⟨(a, b), hpP⟩

/-- **The future-surplus hypothesis for every valid `D`, unconditionally.**
This is the analytic input of §27.3, with the logarithmic-form bound supplied
by Matveev's theorem. -/
theorem hsurplus_of_matveev {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d) (hDne : D.Nonempty)
    (hσ : 1 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹) (hgcd : D.gcd id = 1) (k : ℕ) :
    ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧ 1 ≤ 2 * δ * (2 : ℝ) ^ N ∧
      ∀ M : ℕ, 2 ^ N ≤ M → ∀ p ∈ labelsBelow D k (M + 1), 2 ^ N ≤ labelWeight p →
        8 * δ * (2 : ℝ) ^ N ≤
          (Transfer.prefixCapacity D k M (labelWeight p) : ℝ) - (labelWeight p : ℝ) + 1 := by
  obtain ⟨C, hC, hunif⟩ := exists_two_log_on (primRoots D)
  refine hsurplus_of_two_log hD hDne hσ hgcd k (S := primRoots D) ?_ hC hunif
  intro d hd b e hb he hde
  exact mem_primRoots hd (by have := hD d hd; omega) hb he hde

end Erdos124.Paper.Matveev
