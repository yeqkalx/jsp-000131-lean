import Erdos124.Paper.Sec27_Cert

/-!
# The integer shadow of `σ`

The covering of the small tuples is decided inside Lean.  Rational arithmetic is slow for the
kernel, so the modules `Sec27_SmallData*.lean` test the condition `σ(D) ≥ 1 + 1/1000` through
its integer shadow `sigI D = L · σ(D)` with `L = lcm(1, …, 29)`; this file proves the
equivalence.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

namespace Erdos124.Paper.Small

open Erdos124
open Erdos124.Paper

/-- `lcm(1, …, 29)`. -/
def L : ℕ := 2329089562800

/-- The integer shadow `L · σ(D)` of `σ(D) = ∑_{d ∈ D} 1 / (d − 1)`. -/
def sigI (D : Finset ℕ) : ℕ := ∑ d ∈ D, L / (d - 1)

lemma dvd_L {d : ℕ} (hd3 : 3 ≤ d) (hdN : d ≤ 30) : (d - 1) ∣ L := by
  interval_cases d <;> decide

lemma sigI_cast {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d) (hmax : ∀ d ∈ D, d ≤ 30) :
    (sigI D : ℚ) = (L : ℚ) * ∑ d ∈ D, (d - 1 : ℚ)⁻¹ := by
  unfold sigI
  rw [Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have h3 : 3 ≤ d := hD d hd
  have hne : ((d - 1 : ℕ) : ℚ) ≠ 0 := by
    have : (0 : ℕ) < d - 1 := by omega
    exact_mod_cast this.ne'
  rw [Nat.cast_div (dvd_L (hD d hd) (hmax d hd)) hne, div_eq_mul_inv]
  have hsub : ((d - 1 : ℕ) : ℚ) = (d : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d)]
    norm_num
  rw [hsub]

/-- The integer shadow of `σ(D) ≥ 1 + 1/1000`. -/
lemma sigma_le_sigI {D : Finset ℕ} (hD : ∀ d ∈ D, 3 ≤ d) (hmax : ∀ d ∈ D, d ≤ 30)
    (hσ : 1 + 1 / 1000 ≤ ∑ d ∈ D, (d - 1 : ℚ)⁻¹) : 1001 * L ≤ 1000 * sigI D := by
  have h1 : ((1001 * L : ℕ) : ℚ) ≤ ((1000 * sigI D : ℕ) : ℚ) := by
    push_cast
    rw [sigI_cast hD hmax]
    have h2 : (1 + 1 / 1000 : ℚ) * L ≤ L * ∑ d ∈ D, (d - 1 : ℚ)⁻¹ := by
      calc (1 + 1 / 1000 : ℚ) * L
          ≤ (∑ d ∈ D, (d - 1 : ℚ)⁻¹) * L :=
            mul_le_mul_of_nonneg_right hσ (by norm_num [L])
        _ = L * ∑ d ∈ D, (d - 1 : ℚ)⁻¹ := mul_comm _ _
    calc (1001 : ℚ) * L = 1000 * ((1 + 1 / 1000) * L) := by ring
      _ ≤ 1000 * (L * ∑ d ∈ D, (d - 1 : ℚ)⁻¹) :=
          mul_le_mul_of_nonneg_left h2 (by norm_num)
  exact_mod_cast h1

/-- The bit mask of a tuple: the `d`-th bit of `mask D` is set exactly when `d ∈ D`.  The
covering of the small tuples is decided with `mask p.1 &&& mask D = mask p.1`, which costs the
kernel one bitwise operation instead of a membership test for every element. -/
def mask (D : Finset ℕ) : ℕ := D.fold (· ||| ·) 0 (fun d => 2 ^ d)

lemma testBit_mask (D : Finset ℕ) (x : ℕ) : (mask D).testBit x = decide (x ∈ D) := by
  induction D using Finset.induction_on with
  | empty => simp [mask]
  | insert a s ha ih =>
    have hfold : mask (insert a s) = 2 ^ a ||| mask s := by
      simp [mask, Finset.fold_insert ha]
    rw [hfold, Nat.testBit_or, Nat.testBit_two_pow, ih]
    by_cases h1 : a = x <;> by_cases h2 : x ∈ s <;> simp [h1, h2] <;> omega

lemma subset_of_mask {A B : Finset ℕ} (h : mask A &&& mask B = mask A) : A ⊆ B := by
  intro x hx
  have h1 : (mask A).testBit x = true := by rw [testBit_mask]; simp [hx]
  have h2 : (mask A &&& mask B).testBit x = true := by rw [h]; exact h1
  rw [Nat.testBit_and, testBit_mask, testBit_mask] at h2
  simpa [hx] using h2

/-- The smallest element of a nonempty tuple, and the tuple without it. -/
lemma exists_min {D : Finset ℕ} {n : ℕ} (h : D.card = n + 1) :
    ∃ a, a ∈ D ∧ (∀ x ∈ D, a ≤ x) ∧ (D.erase a).card = n := by
  have hne : D.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨D.min' hne, Finset.min'_mem D hne, fun x hx ↦ Finset.min'_le D x hx, ?_⟩
  rw [Finset.card_erase_of_mem (Finset.min'_mem D hne), h]
  omega

/-- Every tuple of `3` elements is `{a₁, …, a_3}` for some `a₁ < ⋯ < a_3`. -/
lemma tuple3 {D : Finset ℕ} (hcard : D.card = 3) :
    ∃ a b c : ℕ, a < b ∧ b < c ∧ D = {a, b, c} := by
  obtain ⟨a, ha, hamin, h1⟩ := exists_min hcard
  obtain ⟨b, hb, hbmin, h2⟩ := exists_min h1
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h2
  refine ⟨a, b, c, ?_, ?_, ?_⟩
  · have hne : a ≠ b := (Finset.mem_erase.mp hb).1.symm
    have hle : a ≤ b := hamin b (Finset.mem_of_mem_erase hb)
    omega
  · have hmemc : c ∈ ((D).erase a).erase b := by rw [hc]; simp
    have hne : b ≠ c := (Finset.mem_erase.mp hmemc).1.symm
    have hle : b ≤ c := hbmin c (Finset.mem_of_mem_erase hmemc)
    omega
  · calc D = insert a ((D).erase a) := (Finset.insert_erase ha).symm
    _ = insert a (insert b (((D).erase a).erase b)) := congrArg (fun s => insert a (s)) (Finset.insert_erase hb).symm
    _ = insert a (insert b ({c})) := congrArg (fun s => insert a (insert b (s))) hc

/-- Every tuple of `4` elements is `{a₁, …, a_4}` for some `a₁ < ⋯ < a_4`. -/
lemma tuple4 {D : Finset ℕ} (hcard : D.card = 4) :
    ∃ a b c d : ℕ, a < b ∧ b < c ∧ c < d ∧ D = {a, b, c, d} := by
  obtain ⟨a, ha, hamin, h1⟩ := exists_min hcard
  obtain ⟨b, hb, hbmin, h2⟩ := exists_min h1
  obtain ⟨c, hc, hcmin, h3⟩ := exists_min h2
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp h3
  refine ⟨a, b, c, d, ?_, ?_, ?_, ?_⟩
  · have hne : a ≠ b := (Finset.mem_erase.mp hb).1.symm
    have hle : a ≤ b := hamin b (Finset.mem_of_mem_erase hb)
    omega
  · have hne : b ≠ c := (Finset.mem_erase.mp hc).1.symm
    have hle : b ≤ c := hbmin c (Finset.mem_of_mem_erase hc)
    omega
  · have hmemd : d ∈ (((D).erase a).erase b).erase c := by rw [hd]; simp
    have hne : c ≠ d := (Finset.mem_erase.mp hmemd).1.symm
    have hle : c ≤ d := hcmin d (Finset.mem_of_mem_erase hmemd)
    omega
  · calc D = insert a ((D).erase a) := (Finset.insert_erase ha).symm
    _ = insert a (insert b (((D).erase a).erase b)) := congrArg (fun s => insert a (s)) (Finset.insert_erase hb).symm
    _ = insert a (insert b (insert c ((((D).erase a).erase b).erase c))) := congrArg (fun s => insert a (insert b (s))) (Finset.insert_erase hc).symm
    _ = insert a (insert b (insert c ({d}))) := congrArg (fun s => insert a (insert b (insert c (s)))) hd

/-- Every tuple of `5` elements is `{a₁, …, a_5}` for some `a₁ < ⋯ < a_5`. -/
lemma tuple5 {D : Finset ℕ} (hcard : D.card = 5) :
    ∃ a b c d e : ℕ, a < b ∧ b < c ∧ c < d ∧ d < e ∧ D = {a, b, c, d, e} := by
  obtain ⟨a, ha, hamin, h1⟩ := exists_min hcard
  obtain ⟨b, hb, hbmin, h2⟩ := exists_min h1
  obtain ⟨c, hc, hcmin, h3⟩ := exists_min h2
  obtain ⟨d, hd, hdmin, h4⟩ := exists_min h3
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp h4
  refine ⟨a, b, c, d, e, ?_, ?_, ?_, ?_, ?_⟩
  · have hne : a ≠ b := (Finset.mem_erase.mp hb).1.symm
    have hle : a ≤ b := hamin b (Finset.mem_of_mem_erase hb)
    omega
  · have hne : b ≠ c := (Finset.mem_erase.mp hc).1.symm
    have hle : b ≤ c := hbmin c (Finset.mem_of_mem_erase hc)
    omega
  · have hne : c ≠ d := (Finset.mem_erase.mp hd).1.symm
    have hle : c ≤ d := hcmin d (Finset.mem_of_mem_erase hd)
    omega
  · have hmeme : e ∈ ((((D).erase a).erase b).erase c).erase d := by rw [he]; simp
    have hne : d ≠ e := (Finset.mem_erase.mp hmeme).1.symm
    have hle : d ≤ e := hdmin e (Finset.mem_of_mem_erase hmeme)
    omega
  · calc D = insert a ((D).erase a) := (Finset.insert_erase ha).symm
    _ = insert a (insert b (((D).erase a).erase b)) := congrArg (fun s => insert a (s)) (Finset.insert_erase hb).symm
    _ = insert a (insert b (insert c ((((D).erase a).erase b).erase c))) := congrArg (fun s => insert a (insert b (s))) (Finset.insert_erase hc).symm
    _ = insert a (insert b (insert c (insert d (((((D).erase a).erase b).erase c).erase d)))) := congrArg (fun s => insert a (insert b (insert c (s)))) (Finset.insert_erase hd).symm
    _ = insert a (insert b (insert c (insert d ({e})))) := congrArg (fun s => insert a (insert b (insert c (insert d (s))))) he

/-- Every tuple of `6` elements is `{a₁, …, a_6}` for some `a₁ < ⋯ < a_6`. -/
lemma tuple6 {D : Finset ℕ} (hcard : D.card = 6) :
    ∃ a b c d e f : ℕ, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧ D = {a, b, c, d, e, f} := by
  obtain ⟨a, ha, hamin, h1⟩ := exists_min hcard
  obtain ⟨b, hb, hbmin, h2⟩ := exists_min h1
  obtain ⟨c, hc, hcmin, h3⟩ := exists_min h2
  obtain ⟨d, hd, hdmin, h4⟩ := exists_min h3
  obtain ⟨e, he, hemin, h5⟩ := exists_min h4
  obtain ⟨f, hf⟩ := Finset.card_eq_one.mp h5
  refine ⟨a, b, c, d, e, f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hne : a ≠ b := (Finset.mem_erase.mp hb).1.symm
    have hle : a ≤ b := hamin b (Finset.mem_of_mem_erase hb)
    omega
  · have hne : b ≠ c := (Finset.mem_erase.mp hc).1.symm
    have hle : b ≤ c := hbmin c (Finset.mem_of_mem_erase hc)
    omega
  · have hne : c ≠ d := (Finset.mem_erase.mp hd).1.symm
    have hle : c ≤ d := hcmin d (Finset.mem_of_mem_erase hd)
    omega
  · have hne : d ≠ e := (Finset.mem_erase.mp he).1.symm
    have hle : d ≤ e := hdmin e (Finset.mem_of_mem_erase he)
    omega
  · have hmemf : f ∈ (((((D).erase a).erase b).erase c).erase d).erase e := by rw [hf]; simp
    have hne : e ≠ f := (Finset.mem_erase.mp hmemf).1.symm
    have hle : e ≤ f := hemin f (Finset.mem_of_mem_erase hmemf)
    omega
  · calc D = insert a ((D).erase a) := (Finset.insert_erase ha).symm
    _ = insert a (insert b (((D).erase a).erase b)) := congrArg (fun s => insert a (s)) (Finset.insert_erase hb).symm
    _ = insert a (insert b (insert c ((((D).erase a).erase b).erase c))) := congrArg (fun s => insert a (insert b (s))) (Finset.insert_erase hc).symm
    _ = insert a (insert b (insert c (insert d (((((D).erase a).erase b).erase c).erase d)))) := congrArg (fun s => insert a (insert b (insert c (s)))) (Finset.insert_erase hd).symm
    _ = insert a (insert b (insert c (insert d (insert e ((((((D).erase a).erase b).erase c).erase d).erase e))))) := congrArg (fun s => insert a (insert b (insert c (insert d (s))))) (Finset.insert_erase he).symm
    _ = insert a (insert b (insert c (insert d (insert e ({f}))))) := congrArg (fun s => insert a (insert b (insert c (insert d (insert e (s)))))) hf

/-- Every tuple of `7` elements is `{a₁, …, a_7}` for some `a₁ < ⋯ < a_7`. -/
lemma tuple7 {D : Finset ℕ} (hcard : D.card = 7) :
    ∃ a b c d e f g : ℕ, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧ f < g ∧ D = {a, b, c, d, e, f, g} := by
  obtain ⟨a, ha, hamin, h1⟩ := exists_min hcard
  obtain ⟨b, hb, hbmin, h2⟩ := exists_min h1
  obtain ⟨c, hc, hcmin, h3⟩ := exists_min h2
  obtain ⟨d, hd, hdmin, h4⟩ := exists_min h3
  obtain ⟨e, he, hemin, h5⟩ := exists_min h4
  obtain ⟨f, hf, hfmin, h6⟩ := exists_min h5
  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp h6
  refine ⟨a, b, c, d, e, f, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hne : a ≠ b := (Finset.mem_erase.mp hb).1.symm
    have hle : a ≤ b := hamin b (Finset.mem_of_mem_erase hb)
    omega
  · have hne : b ≠ c := (Finset.mem_erase.mp hc).1.symm
    have hle : b ≤ c := hbmin c (Finset.mem_of_mem_erase hc)
    omega
  · have hne : c ≠ d := (Finset.mem_erase.mp hd).1.symm
    have hle : c ≤ d := hcmin d (Finset.mem_of_mem_erase hd)
    omega
  · have hne : d ≠ e := (Finset.mem_erase.mp he).1.symm
    have hle : d ≤ e := hdmin e (Finset.mem_of_mem_erase he)
    omega
  · have hne : e ≠ f := (Finset.mem_erase.mp hf).1.symm
    have hle : e ≤ f := hemin f (Finset.mem_of_mem_erase hf)
    omega
  · have hmemg : g ∈ ((((((D).erase a).erase b).erase c).erase d).erase e).erase f := by rw [hg]; simp
    have hne : f ≠ g := (Finset.mem_erase.mp hmemg).1.symm
    have hle : f ≤ g := hfmin g (Finset.mem_of_mem_erase hmemg)
    omega
  · calc D = insert a ((D).erase a) := (Finset.insert_erase ha).symm
    _ = insert a (insert b (((D).erase a).erase b)) := congrArg (fun s => insert a (s)) (Finset.insert_erase hb).symm
    _ = insert a (insert b (insert c ((((D).erase a).erase b).erase c))) := congrArg (fun s => insert a (insert b (s))) (Finset.insert_erase hc).symm
    _ = insert a (insert b (insert c (insert d (((((D).erase a).erase b).erase c).erase d)))) := congrArg (fun s => insert a (insert b (insert c (s)))) (Finset.insert_erase hd).symm
    _ = insert a (insert b (insert c (insert d (insert e ((((((D).erase a).erase b).erase c).erase d).erase e))))) := congrArg (fun s => insert a (insert b (insert c (insert d (s))))) (Finset.insert_erase he).symm
    _ = insert a (insert b (insert c (insert d (insert e (insert f (((((((D).erase a).erase b).erase c).erase d).erase e).erase f)))))) := congrArg (fun s => insert a (insert b (insert c (insert d (insert e (s)))))) (Finset.insert_erase hf).symm
    _ = insert a (insert b (insert c (insert d (insert e (insert f ({g})))))) := congrArg (fun s => insert a (insert b (insert c (insert d (insert e (insert f (s))))))) hg

/-- Every tuple of `8` elements is `{a₁, …, a_8}` for some `a₁ < ⋯ < a_8`. -/
lemma tuple8 {D : Finset ℕ} (hcard : D.card = 8) :
    ∃ a b c d e f g h : ℕ, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧ f < g ∧ g < h ∧ D = {a, b, c, d, e, f, g, h} := by
  obtain ⟨a, ha, hamin, h1⟩ := exists_min hcard
  obtain ⟨b, hb, hbmin, h2⟩ := exists_min h1
  obtain ⟨c, hc, hcmin, h3⟩ := exists_min h2
  obtain ⟨d, hd, hdmin, h4⟩ := exists_min h3
  obtain ⟨e, he, hemin, h5⟩ := exists_min h4
  obtain ⟨f, hf, hfmin, h6⟩ := exists_min h5
  obtain ⟨g, hg, hgmin, h7⟩ := exists_min h6
  obtain ⟨h, hh⟩ := Finset.card_eq_one.mp h7
  refine ⟨a, b, c, d, e, f, g, h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hne : a ≠ b := (Finset.mem_erase.mp hb).1.symm
    have hle : a ≤ b := hamin b (Finset.mem_of_mem_erase hb)
    omega
  · have hne : b ≠ c := (Finset.mem_erase.mp hc).1.symm
    have hle : b ≤ c := hbmin c (Finset.mem_of_mem_erase hc)
    omega
  · have hne : c ≠ d := (Finset.mem_erase.mp hd).1.symm
    have hle : c ≤ d := hcmin d (Finset.mem_of_mem_erase hd)
    omega
  · have hne : d ≠ e := (Finset.mem_erase.mp he).1.symm
    have hle : d ≤ e := hdmin e (Finset.mem_of_mem_erase he)
    omega
  · have hne : e ≠ f := (Finset.mem_erase.mp hf).1.symm
    have hle : e ≤ f := hemin f (Finset.mem_of_mem_erase hf)
    omega
  · have hne : f ≠ g := (Finset.mem_erase.mp hg).1.symm
    have hle : f ≤ g := hfmin g (Finset.mem_of_mem_erase hg)
    omega
  · have hmemh : h ∈ (((((((D).erase a).erase b).erase c).erase d).erase e).erase f).erase g := by rw [hh]; simp
    have hne : g ≠ h := (Finset.mem_erase.mp hmemh).1.symm
    have hle : g ≤ h := hgmin h (Finset.mem_of_mem_erase hmemh)
    omega
  · calc D = insert a ((D).erase a) := (Finset.insert_erase ha).symm
    _ = insert a (insert b (((D).erase a).erase b)) := congrArg (fun s => insert a (s)) (Finset.insert_erase hb).symm
    _ = insert a (insert b (insert c ((((D).erase a).erase b).erase c))) := congrArg (fun s => insert a (insert b (s))) (Finset.insert_erase hc).symm
    _ = insert a (insert b (insert c (insert d (((((D).erase a).erase b).erase c).erase d)))) := congrArg (fun s => insert a (insert b (insert c (s)))) (Finset.insert_erase hd).symm
    _ = insert a (insert b (insert c (insert d (insert e ((((((D).erase a).erase b).erase c).erase d).erase e))))) := congrArg (fun s => insert a (insert b (insert c (insert d (s))))) (Finset.insert_erase he).symm
    _ = insert a (insert b (insert c (insert d (insert e (insert f (((((((D).erase a).erase b).erase c).erase d).erase e).erase f)))))) := congrArg (fun s => insert a (insert b (insert c (insert d (insert e (s)))))) (Finset.insert_erase hf).symm
    _ = insert a (insert b (insert c (insert d (insert e (insert f (insert g ((((((((D).erase a).erase b).erase c).erase d).erase e).erase f).erase g))))))) := congrArg (fun s => insert a (insert b (insert c (insert d (insert e (insert f (s))))))) (Finset.insert_erase hg).symm
    _ = insert a (insert b (insert c (insert d (insert e (insert f (insert g ({h}))))))) := congrArg (fun s => insert a (insert b (insert c (insert d (insert e (insert f (insert g (s)))))))) hh

end Erdos124.Paper.Small
