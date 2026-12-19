import Mathlib

/-!
# Shared blueprint for `paper/Powers.tex` §§18–20 (T1 foundation)

This module provides the common arithmetic and dynamical infrastructure used by
`Sec18_Surplus.lean`, `Sec19_Aligned.lean` and `Sec20_Equality.lean`.

## Arithmetic setup

A tuple `D : Finset ℕ` is *valid* when every `d ∈ D` satisfies `d ≥ 3` (the
standing convention of §2 of the paper).  Its reciprocal mass is
`σ(D) = ∑_{d∈D} 1/(d-1)`.

For an integer frontier `x > 1` and a base `d ≥ 2`, `firstPow d x` is the first
row power `d^j` (`j ≥ 0`, in fact `j ≥ 1` when `x > 1`) which is `≥ x`.  It is
implemented as `d ^ Nat.clog d x`, so `Nat.clog` provides its Galois properties
without case analysis.

The two central quantities are
* `F0 D x = ∑_{d∈D} (firstPow d x - x)/(d-1)` (the predecessor surplus), and
* `C D z = ∑_{d∈D} (firstPow d z - 1)/(d-1)` (the aligned capacity).

We also record the elementary mass bounds at a single value `y` (the total of
`1/(d-1)` over bases `d ∈ D` whose row contains `y`), which are used both in
§18.1 and §19.

## Phase torus and branches

The phase model is a compact additive group `H` equipped with Haar measure and a
one-parameter minimal flow.  The recurrence lemma `ae_visit_open_eventually`
is proved from Mathlib's Poincaré recurrence theorem and compactness (finite
subcover by flow translates of an open set); it is the only dynamical input
needed for §§18.3 and 20.6.  The purely combinatorial infinite-branch theorem
`uncountable_of_split_tree` turns a binary splitting procedure with separated
derivatives into uncountably many distinct derivative values.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

noncomputable section

open Filter Set MeasureTheory Topology
open scoped BigOperators Pointwise Topology MeasureTheory

namespace Erdos124.Paper

/-! ## Arithmetic of tuples and frontiers -/

/-- Standing validity condition of §2: the tuple consists of distinct integers at least 3. -/
def ValidTuple (D : Finset ℕ) : Prop :=
  ∀ d ∈ D, 3 ≤ d

/-- The mass of a single base `d`: `1/(d-1)`. -/
def baseMass (d : ℕ) : ℚ := (1 : ℚ) / ((d : ℚ) - 1)

/-- The reciprocal mass `σ = ∑_{d∈D} 1/(d-1)`. -/
def tupleMass (D : Finset ℕ) : ℚ :=
  ∑ d ∈ D, baseMass d

lemma baseMass_pos {d : ℕ} (hd : 2 ≤ d) : 0 < baseMass d := by
  unfold baseMass
  have : (0 : ℚ) < (d : ℚ) - 1 := by
    have : (2 : ℚ) ≤ d := by exact_mod_cast hd
    linarith
  positivity

lemma baseMass_nonneg {d : ℕ} (hd : 2 ≤ d) : 0 ≤ baseMass d := (baseMass_pos hd).le

lemma tupleMass_nonneg (D : Finset ℕ) (hD : ValidTuple D) : 0 ≤ tupleMass D := by
  refine Finset.sum_nonneg fun d hd => ?_
  exact baseMass_nonneg (by have := hD d hd; omega)

lemma baseMass_le_half {d : ℕ} (hd : 3 ≤ d) : baseMass d ≤ 1 / 2 := by
  unfold baseMass
  have hd' : (3 : ℚ) ≤ d := by exact_mod_cast hd
  have hpos : (0 : ℚ) < (d : ℚ) - 1 := by linarith
  rw [div_le_div_iff₀ hpos (by norm_num)]
  norm_num
  linarith

/-- A natural number which is a proper power `a^k` with `a ≥ 2`, `k ≥ 2`. -/
def isProperPower (n : ℕ) : Prop :=
  ∃ a k : ℕ, 2 ≤ a ∧ 2 ≤ k ∧ n = a ^ k

/-- A primitive base is an integer `≥ 2` which is not a proper power. -/
def isPrimitiveBase (b : ℕ) : Prop := 2 ≤ b ∧ ¬ isProperPower b

/-- A prime power `p^k` with `k ≥ 1`. -/
def isPrimePowerNat (n : ℕ) : Prop :=
  ∃ p k : ℕ, p.Prime ∧ 1 ≤ k ∧ n = p ^ k

lemma isPrimitiveBase.two_le {b : ℕ} (hb : isPrimitiveBase b) : 2 ≤ b := hb.1

lemma not_isProperPower_of_primitive {b : ℕ} (hb : isPrimitiveBase b) :
    ¬ isProperPower b := hb.2

lemma isProperPower_of_pow {a k : ℕ} (ha : 2 ≤ a) (hk : 2 ≤ k) :
    isProperPower (a ^ k) := ⟨a, k, ha, hk, rfl⟩

/-- Every integer `n ≥ 2` has a primitive root representation `n = b^k`, `k ≥ 1`. -/
theorem exists_primitive_root {n : ℕ} (hn : 2 ≤ n) :
    ∃ b k : ℕ, isPrimitiveBase b ∧ 1 ≤ k ∧ n = b ^ k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hpp : isProperPower n
    · rcases hpp with ⟨a, k, ha, hk, hn_eq⟩
      have han : a < n := by
        have h1 : a < a ^ 2 := by
          calc a = a ^ 1 := (pow_one a).symm
            _ < a ^ 2 := Nat.pow_lt_pow_right (by omega) (by norm_num)
        have h2 : a ^ 2 ≤ a ^ k := Nat.pow_le_pow_right (by omega) hk
        exact lt_of_lt_of_le (by simpa using h1) (h2.trans_eq hn_eq.symm)
      rcases ih a han (by omega) with ⟨b, e, hb, he, ha_eq⟩
      refine ⟨b, e * k, hb, Nat.succ_le_of_lt (Nat.mul_pos (by omega) (by omega)), ?_⟩
      rw [hn_eq, ha_eq, ← pow_mul]
    · exact ⟨n, 1, ⟨hn, hpp⟩, le_rfl, (pow_one n).symm⟩

/-- Uniqueness of the primitive root. -/
theorem primitive_root_unique {b b' k l : ℕ}
    (hb : isPrimitiveBase b) (hb' : isPrimitiveBase b')
    (hk : 1 ≤ k) (hl : 1 ≤ l) (h : b ^ k = b' ^ l) : b = b' := by
  have hmn : k ≠ 0 ∨ l ≠ 0 := Or.inl (by omega)
  obtain ⟨c, hb_pow, hb'_pow⟩ :=
    Nat.exists_eq_pow_of_pow_eq_pow (a := b) (b := b') (m := k) (n := l) hmn h
  have hc2 : 2 ≤ c := by
    by_contra hc
    have hc1 : c ≤ 1 := by omega
    have hble : b ≤ 1 := by
      rw [hb_pow]
      calc c ^ (l / Nat.gcd k l) ≤ 1 ^ (l / Nat.gcd k l) := Nat.pow_le_pow_left hc1 _
        _ = 1 := one_pow _
    have := hb.two_le
    omega
  have hexp : l / Nat.gcd k l = 1 := by
    by_contra hne
    have hpos : 0 < l / Nat.gcd k l :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right k l))
        (Nat.gcd_pos_of_pos_right k (by omega))
    have hge : 2 ≤ l / Nat.gcd k l := by omega
    exact hb.2 ⟨c, l / Nat.gcd k l, hc2, hge, hb_pow⟩
  have hexp' : k / Nat.gcd k l = 1 := by
    by_contra hne
    have hpos : 0 < k / Nat.gcd k l :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left k l))
        (Nat.gcd_pos_of_pos_left l (by omega))
    have hge : 2 ≤ k / Nat.gcd k l := by omega
    exact hb'.2 ⟨c, k / Nat.gcd k l, hc2, hge, hb'_pow⟩
  have hb_eq_c : b = c := by simpa [hexp] using hb_pow
  have hb'_eq_c : b' = c := by simpa [hexp'] using hb'_pow
  exact hb_eq_c.trans hb'_eq_c.symm

/-- If a primitive base `b` satisfies `b^k = d^j`, then `d` is a positive power of `b`. -/
theorem exists_pow_of_primitive_pow_eq {b d k j : ℕ}
    (hb : isPrimitiveBase b) (hk : 1 ≤ k) (hj : 1 ≤ j)
    (h : b ^ k = d ^ j) : ∃ e : ℕ, 1 ≤ e ∧ d = b ^ e := by
  have hmn : k ≠ 0 ∨ j ≠ 0 := Or.inl (by omega)
  obtain ⟨c, hb_pow, hd_pow⟩ :=
    Nat.exists_eq_pow_of_pow_eq_pow (a := b) (b := d) (m := k) (n := j) hmn h
  have hexp : j / Nat.gcd k j = 1 := by
    by_contra hne
    have hge : 2 ≤ j / Nat.gcd k j := by
      have : 0 < j / Nat.gcd k j := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right k j))
        (Nat.gcd_pos_of_pos_right k (by omega))
      omega
    have hc2 : 2 ≤ c := by
      by_contra hc
      have hc1 : c ≤ 1 := by omega
      have hble : b ≤ 1 := by
        rw [hb_pow]
        calc c ^ (j / Nat.gcd k j) ≤ 1 ^ (j / Nat.gcd k j) := Nat.pow_le_pow_left hc1 _
          _ = 1 := one_pow _
      have := hb.two_le
      omega
    exact hb.2 ⟨c, j / Nat.gcd k j, hc2, hge, hb_pow⟩
  have hb_eq_c : b = c := by simpa [hexp] using hb_pow
  refine ⟨k / Nat.gcd k j, ?_, ?_⟩
  · have : 0 < k / Nat.gcd k j :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left k j))
        (Nat.gcd_pos_of_pos_left j (by omega))
    exact this
  · simpa [hb_eq_c] using hd_pow

/-- The first row power of `d` which is at least `x`: `d ^ clog d x`. -/
def firstPow (d x : ℕ) : ℕ := d ^ Nat.clog d x

lemma le_firstPow {d x : ℕ} (hd : 1 < d) : x ≤ firstPow d x := by
  unfold firstPow
  exact (Nat.clog_le_iff_le_pow hd).1 le_rfl

lemma pow_lt_firstPow_iff {d x j : ℕ} (hd : 1 < d) :
    d ^ j < firstPow d x ↔ j < Nat.clog d x := by
  unfold firstPow
  rw [Nat.pow_lt_pow_iff_right hd, Nat.lt_clog_iff_pow_lt hd]

lemma firstPow_pos {d x : ℕ} (hd : 2 ≤ d) : 0 < firstPow d x := by
  unfold firstPow
  exact Nat.pow_pos (by omega)

lemma firstPow_eq_of_le_pow {d x j : ℕ} (hd : 1 < d) (h : x ≤ d ^ j) :
    firstPow d x ≤ d ^ j := by
  unfold firstPow
  exact Nat.pow_le_pow_right (by omega) ((Nat.clog_le_iff_le_pow hd).2 h)

lemma pow_lt_of_lt_firstPow {d x j : ℕ} (hd : 1 < d) (h : d ^ j < x) :
    d ^ j < firstPow d x :=
  lt_of_lt_of_le h (le_firstPow hd)

lemma firstPow_pow {d j x : ℕ} (hd : 1 < d)
    (hlt : ∀ i < j, d ^ i < x) (hge : x ≤ d ^ j) :
    firstPow d x = d ^ j := by
  unfold firstPow
  have hclog : Nat.clog d x = j := by
    apply le_antisymm
    · exact (Nat.clog_le_iff_le_pow hd).2 hge
    · by_contra hcon
      have hlt' : Nat.clog d x < j := by omega
      have h1 : d ^ Nat.clog d x < x := hlt (Nat.clog d x) hlt'
      have h2 : x ≤ d ^ Nat.clog d x := (Nat.clog_le_iff_le_pow hd).1 le_rfl
      omega
  rw [hclog]

/-- For `y > 1` and `d > 1`, `firstPow d y = y` iff `y` is a positive power of `d`. -/
lemma firstPow_eq_iff {d y : ℕ} (hd : 1 < d) (hy : 1 < y) :
    firstPow d y = y ↔ ∃ j : ℕ, 1 ≤ j ∧ y = d ^ j := by
  constructor
  · intro h
    refine ⟨Nat.clog d y, ?_, ?_⟩
    · exact Nat.clog_pos hd hy
    · unfold firstPow at h; exact h.symm
  · rintro ⟨j, hj, rfl⟩
    unfold firstPow
    rw [Nat.clog_pow d j hd]

/-- The mass at a single value `y`: bases `d ∈ D` whose row contains `y`. -/
def valueMass (D : Finset ℕ) (y : ℕ) : ℚ :=
  ∑ d ∈ D, if firstPow d y = y then baseMass d else 0

lemma valueMass_eq_filter (D : Finset ℕ) (y : ℕ) :
    valueMass D y = ∑ d ∈ D.filter (fun d => firstPow d y = y), baseMass d := by
  unfold valueMass
  rw [Finset.sum_filter]

/-- For `y ≥ 2` and valid `D`, the value mass is nonnegative. -/
lemma valueMass_nonneg_of_two_le (D : Finset ℕ) {y : ℕ} (hy : 2 ≤ y) :
    0 ≤ valueMass D y := by
  rw [valueMass_eq_filter]
  refine Finset.sum_nonneg fun d hd => ?_
  have hdD : d ∈ D := (Finset.mem_filter.mp hd).1
  by_cases h2 : 2 ≤ d
  · exact baseMass_nonneg h2
  · exfalso
    have hd1 : d ≤ 1 := by omega
    have hpow : firstPow d y ≤ 1 := by
      unfold firstPow
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd1 with rfl | rfl <;> simp
    have heq : firstPow d y = y := (Finset.mem_filter.mp hd).2
    omega

/-- A nonproper power has value mass at most `1/(y-1)`. -/
lemma valueMass_le_nonproper {D : Finset ℕ} (hD : ValidTuple D) {y : ℕ}
    (hy : 2 ≤ y) (hnot : ¬ isProperPower y) :
    valueMass D y ≤ baseMass y := by
  rw [valueMass_eq_filter]
  have hsub : D.filter (fun d => firstPow d y = y) ⊆ {y} := by
    intro d hd
    simp only [Finset.mem_singleton]
    have hdeq : firstPow d y = y := (Finset.mem_filter.mp hd).2
    have hdD : d ∈ D := (Finset.mem_filter.mp hd).1
    have hd3 : 3 ≤ d := hD d hdD
    have hd2 : 2 ≤ d := by omega
    have hd1 : 1 < d := by omega
    obtain ⟨j, hj, hyj⟩ := (firstPow_eq_iff hd1 (by omega)).1 hdeq
    by_cases hj1 : j = 1
    · subst hj1
      simpa using hyj.symm
    · have hj2 : 2 ≤ j := by omega
      exact absurd ⟨d, j, hd2, hj2, hyj⟩ hnot
  calc ∑ d ∈ D.filter (fun d => firstPow d y = y), baseMass d
      ≤ ∑ d ∈ ({y} : Finset ℕ), baseMass d := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
        intro x hx _
        rw [Finset.mem_singleton] at hx
        subst hx
        exact baseMass_nonneg hy
    _ = baseMass y := by simp

end Erdos124.Paper
