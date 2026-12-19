import Mathlib
import Erdos124.Paper.Sec04_Interp

/-!
# Two low-cost annuli at a prescribed separation

This file follows `paper/Powers.tex` §8 (`ch:pair`, lines 763–887).

The concrete objects of §8 (nearest integers, carries, windows, annuli, row weights,
first/last indices, rational endpoint approximations and their expansion) are defined here,
and the elementary rounding/carry/expansion estimates are proved unconditionally.

The external analytic input is isolated in `UniformIntervalTest` (§8.1, the Evertse–Ferretti
interval test supplied by T3).  The paper's reduction from a pair of low-carry annuli to that
test is recorded in `PairReductionBridge`.
-/

noncomputable section

open Real Filter Set
open scoped BigOperators

namespace Erdos124.Paper.Pair

open Erdos124.Paper (MultiplicativelyIndependent ratLogHeight)

/-! ## Nearest integers, phase distances and rows -/

/-- Tie-broken nearest integer to `x` (ties toward `+∞`). -/
def nearest (x : ℝ) : ℤ := round x

/-- Signed rounding error `x - nearest x`. -/
def phaseErr (x : ℝ) : ℝ := x - (nearest x : ℝ)

/-- Distance from `x` to the nearest integer. -/
def phaseDist (x : ℝ) : ℝ := |phaseErr x|

lemma phaseErr_eq (x : ℝ) : phaseErr x = x - (round x : ℝ) := rfl

lemma phaseDist_eq_abs (x : ℝ) : phaseDist x = |x - (round x : ℝ)| := rfl

lemma phaseDist_nonneg (x : ℝ) : 0 ≤ phaseDist x := abs_nonneg _

lemma phaseDist_le_half (x : ℝ) : phaseDist x ≤ 1 / 2 := by
  unfold phaseDist phaseErr nearest
  exact abs_sub_round x

lemma phaseDist_le_int (x : ℝ) (m : ℤ) : phaseDist x ≤ |x - (m : ℝ)| := by
  unfold phaseDist phaseErr nearest
  exact round_le x m

lemma nearest_add_int (x : ℝ) (m : ℤ) : nearest (x + m) = nearest x + m := by
  unfold nearest
  simp

lemma abs_phaseErr_le_half (x : ℝ) : |phaseErr x| ≤ 1 / 2 :=
  phaseDist_le_half x

/-- Row weights `w_{d,k} = u * d^k`. -/
def rowW (u : ℝ) (d : ℕ) (k : ℤ) : ℝ := u * (d : ℝ) ^ k

lemma rowW_succ {u : ℝ} {d : ℕ} (hd : (d : ℝ) ≠ 0) (k : ℤ) :
    rowW u d (k + 1) = (d : ℝ) * rowW u d k := by
  unfold rowW
  rw [zpow_add₀ hd, zpow_one]
  ring

lemma rowW_pos {u : ℝ} {d : ℕ} (hu : 0 < u) (hd : 0 < d) (k : ℤ) :
    0 < rowW u d k := by
  unfold rowW
  exact mul_pos hu (zpow_pos (by exact_mod_cast hd) k)

lemma log_rowW {u : ℝ} {d : ℕ} (hu : 0 < u) (hd : 0 < d) (k : ℤ) :
    Real.log (rowW u d k) = Real.log u + (k : ℝ) * Real.log (d : ℝ) := by
  unfold rowW
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [Real.log_mul hu.ne' (zpow_ne_zero k hd'), Real.log_zpow]

/-- Carries at transition `k → k+1`, counting only the two adjacent distances. -/
def carry (u : ℝ) (d : ℕ) (k : ℤ) (θ : ℝ) : ℤ :=
  nearest (rowW u d (k + 1) * |θ|) - (d : ℤ) * nearest (rowW u d k * |θ|)

lemma carry_eq_phaseErr {u : ℝ} {d : ℕ} (hd : (d : ℝ) ≠ 0) (k : ℤ) (θ : ℝ) :
    (carry u d k θ : ℝ) =
      (d : ℝ) * phaseErr (rowW u d k * |θ|) -
        phaseErr (rowW u d (k + 1) * |θ|) := by
  unfold carry phaseErr nearest
  have hz : rowW u d (k + 1) * |θ| = (d : ℝ) * (rowW u d k * |θ|) := by
    rw [rowW_succ hd]
    ring
  rw [hz]
  push_cast
  ring

lemma abs_carry_le {u : ℝ} {d : ℕ} (hd : (d : ℝ) ≠ 0) (hdpos : 0 ≤ (d : ℝ))
    (k : ℤ) (θ : ℝ) : |(carry u d k θ : ℝ)| ≤ (d : ℝ) + 1 := by
  rw [carry_eq_phaseErr hd]
  have he1 : |phaseErr (rowW u d k * |θ|)| ≤ 1 / 2 := abs_phaseErr_le_half _
  have he2 : |phaseErr (rowW u d (k + 1) * |θ|)| ≤ 1 / 2 := abs_phaseErr_le_half _
  calc |(d : ℝ) * phaseErr (rowW u d k * |θ|) -
        phaseErr (rowW u d (k + 1) * |θ|)|
      ≤ |(d : ℝ) * phaseErr (rowW u d k * |θ|)| +
          |phaseErr (rowW u d (k + 1) * |θ|)| := abs_sub _ _
    _ = (d : ℝ) * |phaseErr (rowW u d k * |θ|)| +
          |phaseErr (rowW u d (k + 1) * |θ|)| := by
        rw [abs_mul, abs_of_nonneg hdpos]
    _ ≤ (d : ℝ) * (1 / 2) + 1 / 2 := by gcongr
    _ ≤ (d : ℝ) + 1 := by linarith

/-- If both adjacent distances are `< 1/(d+1)`, the carry vanishes. -/
lemma carry_eq_zero_of_phaseDist_lt {u : ℝ} {d : ℕ} (hd : (d : ℝ) ≠ 0)
    (hdpos : 0 ≤ (d : ℝ)) (k : ℤ) (θ : ℝ)
    (h1 : phaseDist (rowW u d k * |θ|) < 1 / ((d : ℝ) + 1))
    (h2 : phaseDist (rowW u d (k + 1) * |θ|) < 1 / ((d : ℝ) + 1)) :
    carry u d k θ = 0 := by
  have hcarry : |(carry u d k θ : ℝ)| < 1 := by
    rw [carry_eq_phaseErr hd]
    have h1' : |phaseErr (rowW u d k * |θ|)| < 1 / ((d : ℝ) + 1) := h1
    have h2' : |phaseErr (rowW u d (k + 1) * |θ|)| < 1 / ((d : ℝ) + 1) := h2
    calc |(d : ℝ) * phaseErr (rowW u d k * |θ|) -
          phaseErr (rowW u d (k + 1) * |θ|)|
        ≤ |(d : ℝ) * phaseErr (rowW u d k * |θ|)| +
            |phaseErr (rowW u d (k + 1) * |θ|)| := abs_sub _ _
      _ = (d : ℝ) * |phaseErr (rowW u d k * |θ|)| +
            |phaseErr (rowW u d (k + 1) * |θ|)| := by
          rw [abs_mul, abs_of_nonneg hdpos]
      _ < (d : ℝ) * (1 / ((d : ℝ) + 1)) + 1 / ((d : ℝ) + 1) := by
          gcongr
      _ = 1 := by
          have hd1 : (d : ℝ) + 1 ≠ 0 := by positivity
          field_simp
  have hcLt : (carry u d k θ : ℝ) < 1 := (abs_lt.mp hcarry).2
  have hcGt : (-1 : ℝ) < (carry u d k θ : ℝ) := (abs_lt.mp hcarry).1
  have hcLt' : carry u d k θ < (1 : ℤ) := by exact_mod_cast hcLt
  have hcGt' : (-1 : ℤ) < carry u d k θ := by exact_mod_cast hcGt
  omega

/-! ## Windows, annuli, support and cost -/

/-- Annulus `𝒜_j = {θ : e^{-j-1} ≤ |θ| ≤ e^{-j}}`. -/
def annulus (j θ : ℝ) : Prop :=
  Real.exp (-j - 1) ≤ |θ| ∧ |θ| ≤ Real.exp (-j)

/-- A row weight lies in the relative window `[j + ηr, j + 3r]` (equation (1)). -/
def inWindow (u : ℝ) (d : ℕ) (j r η : ℝ) (k : ℤ) : Prop :=
  j + η * r ≤ Real.log (rowW u d k) ∧ Real.log (rowW u d k) ≤ j + 3 * r

/-- A coarse integer interval containing all indices in the window, with two units of margin. -/
noncomputable def pairKRaw (u : ℝ) (d : ℕ) (j r η : ℝ) : Finset ℤ :=
  Finset.Icc (⌊(j + η * r - Real.log u) / Real.log (d : ℝ)⌋ - 2)
    (⌈(j + 3 * r - Real.log u) / Real.log (d : ℝ)⌉ + 2)

/-- The indices whose row weights lie in the window. -/
noncomputable def winK (u : ℝ) (d : ℕ) (j r η : ℝ) : Finset ℤ := by
  classical
  exact (pairKRaw u d j r η).filter (fun k => inWindow u d j r η k)

/-- Supports of nonzero carries with both adjacent weights in the window. -/
noncomputable def carrySupport (u : ℝ) (d : ℕ) (j r η : ℝ) (θ : ℝ) : Finset ℤ := by
  classical
  exact (winK u d j r η).filter
    (fun k => inWindow u d j r η (k + 1) ∧ carry u d k θ ≠ 0)

/-- Number of carries in the window. -/
noncomputable def carryCount (u : ℝ) (d : ℕ) (j r η : ℝ) (θ : ℝ) : ℕ :=
  (carrySupport u d j r η θ).card

/-- Sum of squared distances to the nearest integer for row weights in the window. -/
noncomputable def phaseCostRow (u : ℝ) (d : ℕ) (j r η : ℝ) (θ : ℝ) : ℝ :=
  ∑ k ∈ winK u d j r η, (phaseDist (rowW u d k * |θ|)) ^ 2

lemma mem_pairKRaw_of_inWindow {u : ℝ} {d : ℕ} (hu : 0 < u) (hd : 2 ≤ d)
    {j r η : ℝ} {k : ℤ} (hwin : inWindow u d j r η k) :
    k ∈ pairKRaw u d j r η := by
  classical
  have hd0 : 0 < d := by omega
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd0
  have hld : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  have hlog := log_rowW (u := u) (d := d) hu hd0 k
  unfold inWindow at hwin
  rw [hlog] at hwin
  obtain ⟨hlo, hhi⟩ := hwin
  have h1 : (j + η * r - Real.log u) / Real.log (d : ℝ) ≤ (k : ℝ) := by
    rw [div_le_iff₀ hld]
    linarith
  have h2 : (k : ℝ) ≤ (j + 3 * r - Real.log u) / Real.log (d : ℝ) := by
    rw [le_div_iff₀ hld]
    linarith
  rw [pairKRaw, Finset.mem_Icc]
  constructor
  · have hfl : ⌊(j + η * r - Real.log u) / Real.log (d : ℝ)⌋ ≤ k := by
      rw [Int.floor_le_iff]
      have : ((k : ℝ) < (k : ℝ) + 1) := by linarith
      exact lt_of_le_of_lt h1 this
    omega
  · have hce : (k : ℝ) ≤ (⌈(j + 3 * r - Real.log u) / Real.log (d : ℝ)⌉ : ℝ) :=
      h2.trans (Int.le_ceil _)
    have hce' : k ≤ ⌈(j + 3 * r - Real.log u) / Real.log (d : ℝ)⌉ := by
      exact_mod_cast hce
    omega

lemma mem_winK_iff {u : ℝ} {d : ℕ} (hu : 0 < u) (hd : 2 ≤ d) (j r η : ℝ) (k : ℤ) :
    k ∈ winK u d j r η ↔ inWindow u d j r η k := by
  classical
  unfold winK
  constructor
  · intro hk
    exact (Finset.mem_filter.mp hk).2
  · intro hk
    exact Finset.mem_filter.mpr ⟨mem_pairKRaw_of_inWindow hu hd hk, hk⟩

lemma mem_carrySupport_iff {u : ℝ} {d : ℕ} (hu : 0 < u) (hd : 2 ≤ d)
    (j r η θ : ℝ) (k : ℤ) :
    k ∈ carrySupport u d j r η θ ↔
      inWindow u d j r η k ∧ inWindow u d j r η (k + 1) ∧ carry u d k θ ≠ 0 := by
  classical
  unfold carrySupport
  simp only [Finset.mem_filter, mem_winK_iff hu hd]

lemma carrySupport_subset_winK (u : ℝ) (d : ℕ) (j r η θ : ℝ) :
    carrySupport u d j r η θ ⊆ winK u d j r η := by
  classical
  intro k hk
  exact (Finset.mem_filter.mp hk).1

/-! ## Carries versus phase cost -/

/-- Every carry forces one of its two adjacent distances to be at least `1/(d+1)`. -/
lemma large_phaseDist_of_carry_ne_zero {u : ℝ} {d : ℕ} (hd0 : 0 < d) (k : ℤ) (θ : ℝ)
    (hc : carry u d k θ ≠ 0) :
    1 / ((d : ℝ) + 1) ≤ phaseDist (rowW u d k * |θ|) ∨
      1 / ((d : ℝ) + 1) ≤ phaseDist (rowW u d (k + 1) * |θ|) := by
  by_contra h
  push Not at h
  have hdR : ((d : ℝ) ≠ 0) := by exact_mod_cast hd0.ne'
  have hdnonneg : (0 : ℝ) ≤ (d : ℝ) := by positivity
  exact hc (carry_eq_zero_of_phaseDist_lt hdR hdnonneg k θ h.1 h.2)

/-- Counting bound: `#carries ≤ 2 (d+1)² : Σ ||w_{d,k}θ||²`. -/
theorem carryCount_le_phaseCostRow {u : ℝ} {d : ℕ} (hu : 0 < u) (hd : 2 ≤ d)
    (j r η : ℝ) (θ : ℝ) :
    (carryCount u d j r η θ : ℝ) ≤
      2 * ((d : ℝ) + 1) ^ 2 * phaseCostRow u d j r η θ := by
  classical
  set W := winK u d j r η with hW
  set C := carrySupport u d j r η θ with hC
  set L := W.filter (fun p => 1 / ((d : ℝ) + 1) ≤ phaseDist (rowW u d p * |θ|)) with hL
  have hd0 : 0 < d := by omega
  have hdRpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
  have hdR0 : (d : ℝ) + 1 ≠ 0 := by positivity
  -- the witness map `k ↦ (position, side)`
  let f : ℤ → ℤ × Bool := fun k =>
    if 1 / ((d : ℝ) + 1) ≤ phaseDist (rowW u d k * |θ|) then (k, false) else (k + 1, true)
  have hC_sub : C ⊆ W := carrySupport_subset_winK u d j r η θ
  have hmap_mem : ∀ k ∈ C, f k ∈ L ×ˢ (Finset.univ : Finset Bool) := by
    intro k hk
    have hk' := (mem_carrySupport_iff hu hd j r η θ k).mp hk
    have hkw : k ∈ W := hC_sub hk
    have hkw1 : k + 1 ∈ W := (mem_winK_iff hu hd j r η (k + 1)).mpr hk'.2.1
    have hcarry : carry u d k θ ≠ 0 := hk'.2.2
    have hlarge := large_phaseDist_of_carry_ne_zero hd0 k θ hcarry
    unfold f
    split_ifs with h
    · exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hkw, h⟩, Finset.mem_univ _⟩
    · have hge : 1 / ((d : ℝ) + 1) ≤ phaseDist (rowW u d (k + 1) * |θ|) := by
        rcases hlarge with h1 | h2
        · exact (h h1).elim
        · exact h2
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hkw1, hge⟩, Finset.mem_univ _⟩
  have hf_inj : Set.InjOn f (C : Set ℤ) := by
    intro k1 hk1 k2 hk2 hfeq
    have h1 := (mem_carrySupport_iff hu hd j r η θ k1).mp hk1
    have h2 := (mem_carrySupport_iff hu hd j r η θ k2).mp hk2
    unfold f at hfeq
    split_ifs at hfeq with hA hB hA hB <;> simp_all <;> omega
  calc (C.card : ℝ) = ((C.image f).card : ℝ) := by
        rw [Finset.card_image_of_injOn hf_inj]
    _ ≤ ((L ×ˢ (Finset.univ : Finset Bool)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
          exact hmap_mem k hk)
    _ = (L.card : ℝ) * 2 := by simp
    _ ≤ 2 * ((d : ℝ) + 1) ^ 2 * phaseCostRow u d j r η θ := by
        have hcost : ∑ p ∈ L, (phaseDist (rowW u d p * |θ|)) ^ 2 ≤ phaseCostRow u d j r η θ := by
          unfold phaseCostRow
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun p hp => by
              have := (Finset.mem_filter.mp hp).1
              simpa [hL] using this)
            (fun p hp _ => sq_nonneg _)
        have hlow : (L.card : ℝ) * (1 / ((d : ℝ) + 1)) ^ 2 ≤
            ∑ p ∈ L, (phaseDist (rowW u d p * |θ|)) ^ 2 := by
          have hterm : ∀ p ∈ L, (1 / ((d : ℝ) + 1)) ^ 2 ≤
              (phaseDist (rowW u d p * |θ|)) ^ 2 := by
            intro p hp
            have hpge := (Finset.mem_filter.mp hp).2
            have hpos : 0 ≤ 1 / ((d : ℝ) + 1) := by positivity
            exact pow_le_pow_left₀ hpos hpge 2
          calc (L.card : ℝ) * (1 / ((d : ℝ) + 1)) ^ 2
              = ∑ _p ∈ L, (1 / ((d : ℝ) + 1)) ^ 2 := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ p ∈ L, (phaseDist (rowW u d p * |θ|)) ^ 2 :=
                Finset.sum_le_sum hterm
        have hcard : (L.card : ℝ) ≤
            ((d : ℝ) + 1) ^ 2 * phaseCostRow u d j r η θ := by
          have hsq : ((d : ℝ) + 1) ^ 2 * (1 / ((d : ℝ) + 1)) ^ 2 = 1 := by
            field_simp
          have h1 : (L.card : ℝ) ≤
              ((d : ℝ) + 1) ^ 2 * ∑ p ∈ L, (phaseDist (rowW u d p * |θ|)) ^ 2 := by
            calc (L.card : ℝ) = (L.card : ℝ) * 1 := (mul_one _).symm
              _ = (L.card : ℝ) *
                    (((d : ℝ) + 1) ^ 2 * (1 / ((d : ℝ) + 1)) ^ 2) := by rw [hsq]
              _ = ((d : ℝ) + 1) ^ 2 *
                    ((L.card : ℝ) * (1 / ((d : ℝ) + 1)) ^ 2) := by ring
              _ ≤ ((d : ℝ) + 1) ^ 2 *
                    ∑ p ∈ L, (phaseDist (rowW u d p * |θ|)) ^ 2 := by gcongr
          calc (L.card : ℝ)
              ≤ ((d : ℝ) + 1) ^ 2 * ∑ p ∈ L, (phaseDist (rowW u d p * |θ|)) ^ 2 := h1
            _ ≤ ((d : ℝ) + 1) ^ 2 * phaseCostRow u d j r η θ := by
                gcongr
        nlinarith

end Erdos124.Paper.Pair
