import Erdos124.Paper.Sec27_Surplus
import Erdos124.External.MatveevBridge

/-!
# Section 27: distinct primitive bases are multiplicatively independent

`Erdos124.External.two_log_lower_bound` is stated for two *multiplicatively
independent* integers.  The pairs used in `Sec27_Surplus` are pairs of distinct
primitive bases, so this file supplies the missing bridge:

* `mulIndep_of_isPrim` — two distinct primitive bases are multiplicatively
  independent in the sense of `Erdos124.External.MultiplicativelyIndependent`.

The only number-theoretic input is the uniqueness of the primitive root
(`Surplus.prim_root_unique`), which is already proved in `Sec27_Surplus`.

Nothing here uses `sorry`, `admit`, a custom axiom or `native_decide`.
-/

namespace Erdos124.Paper.PrimIndep

open Erdos124.Paper.Surplus

private lemma pow_eq_one_of_ge_two {x : ℝ} (hx : 2 ≤ x) {k : ℕ} (h : x ^ k = 1) : k = 0 := by
  by_contra h0
  have hk1 : 1 ≤ k := Nat.pos_of_ne_zero h0
  have h4 : x ≤ x ^ k := by
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ k := pow_le_pow_right₀ (by linarith) hk1
  linarith

private lemma zpow_eq_pow_toNat {x : ℝ} {n : ℤ} (hn : 0 ≤ n) : x ^ n = x ^ n.toNat := by
  have h1 : x ^ n = x ^ (n.toNat : ℤ) := by rw [Int.toNat_of_nonneg hn]
  rw [h1, zpow_natCast]

private lemma zpow_ge_two {x : ℝ} (hx : 2 ≤ x) {n : ℤ} (hn : 0 < n) : 2 ≤ x ^ n := by
  rw [zpow_eq_pow_toNat hn.le]
  have hk1 : 1 ≤ n.toNat := by
    have : (0 : ℤ) < (n.toNat : ℤ) := by rw [Int.toNat_of_nonneg hn.le]; omega
    omega
  calc 2 ≤ x := hx
    _ = x ^ 1 := (pow_one x).symm
    _ ≤ x ^ n.toNat := pow_le_pow_right₀ (by linarith) hk1

private lemma zpow_le_half {x : ℝ} (hx : 2 ≤ x) {n : ℤ} (hn : n < 0) : x ^ n ≤ 1 / 2 := by
  have hpos : 0 < -n := by omega
  have h1 : x ^ n = (x ^ (-n))⁻¹ := by
    have h2 : x ^ (- -n) = (x ^ (-n))⁻¹ := zpow_neg x (-n)
    rwa [neg_neg] at h2
  rw [h1]
  have h2 : 2 ≤ x ^ (-n) := zpow_ge_two hx hpos
  have h3 : (x ^ (-n))⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2
  linarith [show (1 : ℝ) / 2 = (2 : ℝ)⁻¹ by norm_num]

private lemma zpow_eq_one_of_ge_two {x : ℝ} (hx : 2 ≤ x) {n : ℤ} (h : x ^ n = 1) : n = 0 := by
  by_cases hn : 0 ≤ n
  · have h1 : x ^ (n.toNat : ℤ) = 1 := by
      rw [Int.toNat_of_nonneg hn]
      exact h
    rw [zpow_natCast] at h1
    have h3 : n.toNat = 0 := pow_eq_one_of_ge_two hx h1
    have h4 : (n.toNat : ℤ) = 0 := by exact_mod_cast h3
    rwa [Int.toNat_of_nonneg hn] at h4
  · have hn' : n < 0 := by omega
    have h1 : x ^ (-n) = 1 := by
      have h2 : x ^ (-n) = (x ^ n)⁻¹ := zpow_neg x n
      rw [h2, h, inv_one]
    have hpos : 0 ≤ -n := by omega
    have h1' : x ^ ((-n).toNat : ℤ) = 1 := by
      rw [Int.toNat_of_nonneg hpos]
      exact h1
    rw [zpow_natCast] at h1'
    have h3 : (-n).toNat = 0 := pow_eq_one_of_ge_two hx h1'
    have h4 : ((-n).toNat : ℤ) = 0 := by exact_mod_cast h3
    rw [Int.toNat_of_nonneg hpos] at h4
    omega

/-- **Two distinct primitive bases are multiplicatively independent.**
This is the hypothesis of `Erdos124.External.two_log_lower_bound` in the
application of §27.3. -/
theorem mulIndep_of_isPrim {a b : ℕ} (ha : IsPrim a) (hb : IsPrim b) (hne : a ≠ b) :
    External.MultiplicativelyIndependent a b := by
  intro m n h
  have ha2 : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha.1
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb.1
  have hapos : ∀ t : ℤ, 0 < (a : ℝ) ^ t :=
    fun t ↦ zpow_pos (by exact_mod_cast (by have := ha.1; omega : 0 < a)) t
  have hbpos : ∀ t : ℤ, 0 < (b : ℝ) ^ t :=
    fun t ↦ zpow_pos (by exact_mod_cast (by have := hb.1; omega : 0 < b)) t
  by_cases hm : m = 0
  · subst hm
    have h1 : (b : ℝ) ^ n = 1 := by simpa using h
    exact ⟨rfl, zpow_eq_one_of_ge_two hb2 h1⟩
  by_cases hn : n = 0
  · subst hn
    have h1 : (a : ℝ) ^ m = 1 := by simpa using h
    exact ⟨zpow_eq_one_of_ge_two ha2 h1, rfl⟩
  rcases lt_or_gt_of_ne hm with hm' | hm'
  · rcases lt_or_gt_of_ne hn with hn' | hn'
    · exfalso
      have h1 : (a : ℝ) ^ m ≤ 1 / 2 := zpow_le_half ha2 hm'
      have h2 : (b : ℝ) ^ n ≤ 1 / 2 := zpow_le_half hb2 hn'
      have h5 : (a : ℝ) ^ m * (b : ℝ) ^ n ≤ (1 / 2 : ℝ) * (1 / 2) :=
        mul_le_mul h1 h2 (hbpos n).le (by norm_num)
      linarith
    · exfalso
      have h1 : (b : ℝ) ^ n = (a : ℝ) ^ (-m) := by
        calc (b : ℝ) ^ n = (b : ℝ) ^ n * ((a : ℝ) ^ m * ((a : ℝ) ^ m)⁻¹) := by
              rw [mul_inv_cancel₀ (hapos m).ne', mul_one]
          _ = (a : ℝ) ^ m * (b : ℝ) ^ n * ((a : ℝ) ^ m)⁻¹ := by ring
          _ = 1 * ((a : ℝ) ^ m)⁻¹ := by rw [h]
          _ = ((a : ℝ) ^ m)⁻¹ := one_mul _
          _ = (a : ℝ) ^ (-m) := (zpow_neg (a : ℝ) m).symm
      have hp : 0 ≤ -m := by omega
      have h2 : (b : ℝ) ^ n.toNat = (a : ℝ) ^ (-m).toNat := by
        rw [← zpow_eq_pow_toNat hn'.le, ← zpow_eq_pow_toNat hp, h1]
      have h3 : b ^ n.toNat = a ^ (-m).toNat := by
        have h4 : ((b ^ n.toNat : ℕ) : ℝ) = ((a ^ (-m).toNat : ℕ) : ℝ) := by
          simp only [Nat.cast_pow]; exact h2
        exact Nat.cast_injective h4
      have hk1 : 1 ≤ (-m).toNat := by
        have h4 : (0 : ℤ) < ((-m).toNat : ℤ) := by rw [Int.toNat_of_nonneg hp]; omega
        omega
      have hk2 : 1 ≤ n.toNat := by
        have h4 : (0 : ℤ) < (n.toNat : ℤ) := by rw [Int.toNat_of_nonneg hn'.le]; omega
        omega
      exact hne (prim_root_unique ha hb hk1 hk2 h3.symm)
  · rcases lt_or_gt_of_ne hn with hn' | hn'
    · exfalso
      have h1 : (a : ℝ) ^ m = (b : ℝ) ^ (-n) := by
        calc (a : ℝ) ^ m = (a : ℝ) ^ m * ((b : ℝ) ^ n * ((b : ℝ) ^ n)⁻¹) := by
              rw [mul_inv_cancel₀ (hbpos n).ne', mul_one]
          _ = (a : ℝ) ^ m * (b : ℝ) ^ n * ((b : ℝ) ^ n)⁻¹ := by ring
          _ = 1 * ((b : ℝ) ^ n)⁻¹ := by rw [h]
          _ = ((b : ℝ) ^ n)⁻¹ := one_mul _
          _ = (b : ℝ) ^ (-n) := (zpow_neg (b : ℝ) n).symm
      have hq : 0 ≤ -n := by omega
      have h2 : (a : ℝ) ^ m.toNat = (b : ℝ) ^ (-n).toNat := by
        rw [← zpow_eq_pow_toNat hm'.le, ← zpow_eq_pow_toNat hq, h1]
      have h3 : a ^ m.toNat = b ^ (-n).toNat := by
        have h4 : ((a ^ m.toNat : ℕ) : ℝ) = ((b ^ (-n).toNat : ℕ) : ℝ) := by
          simp only [Nat.cast_pow]; exact h2
        exact Nat.cast_injective h4
      have hk1 : 1 ≤ m.toNat := by
        have h4 : (0 : ℤ) < (m.toNat : ℤ) := by rw [Int.toNat_of_nonneg hm'.le]; omega
        omega
      have hk2 : 1 ≤ (-n).toNat := by
        have h4 : (0 : ℤ) < ((-n).toNat : ℤ) := by rw [Int.toNat_of_nonneg hq]; omega
        omega
      exact hne (prim_root_unique ha hb hk1 hk2 h3)
    · exfalso
      have h1 : 2 ≤ (a : ℝ) ^ m := zpow_ge_two ha2 hm'
      have h2 : 2 ≤ (b : ℝ) ^ n := zpow_ge_two hb2 hn'
      have h4 : (2 : ℝ) * 2 ≤ (a : ℝ) ^ m * (b : ℝ) ^ n :=
        mul_le_mul h1 h2 (by norm_num) (by linarith)
      linarith

end Erdos124.Paper.PrimIndep
