import Mathlib

/-!
# Section 4 of Howe–Huffman–Kohlmeyer–Kruer, *Sums of distinct powers after finite deletion*

This file formalizes the interpolation estimate of `paper/Powers.tex`
§4 (`ch:interp`, lines 423–501), together with the explicit polynomial
bound needed later in §25.2 (T13).

The file is self-contained and uses no `sorry`, `admit`, custom axiom or
`native_decide`.  The deep arithmetic and algebraic-geometric inputs that
belong to the project prerequisites are exposed as explicit fields of the
structure `InterpolationBridge`:

* `matveev` is the two-logarithm lower bound (interp-1), supplied by T2
  (`MatveevBridge.lean`);
* `vanishing_poly` is the determinant/Taylor-approximation construction of
  §4.2;
* `collinear_extraction` and `collinear_bound` are the affine Bézout zero
  estimates of §4.3, supplied by T3 (`SubspaceBridge.lean`).

All logical deductions in this file are proved unconditionally from these
inputs.  In particular the main counting theorem (`interp_main`), the
polynomial form `|S| ≤ (L+B)^5` (`interp_card_le_poly`), and the explicit
rational `D = 1`, `|S| ≤ m^7` variant (`interp_poly_bound_rational`) are
derived here without gaps.
-/

noncomputable section

open Real Complex Filter
open scoped BigOperators

namespace Erdos124.Paper

/-! ## Basic notation of §4 -/

/-- Pairs of integer exponents `(p,q)`. -/
abbrev ZPair := ℤ × ℤ

/-- `z(p,q) = q log b - p log a` (interp-2). -/
def zExpr (a b : ℕ) (s : ZPair) : ℝ :=
  (s.2 : ℝ) * Real.log (b : ℝ) - (s.1 : ℝ) * Real.log (a : ℝ)

@[simp] lemma zExpr_zero (a b : ℕ) : zExpr a b (0, 0) = 0 := by
  simp [zExpr]

lemma zExpr_add (a b : ℕ) (s t : ZPair) :
    zExpr a b (s + t) = zExpr a b s + zExpr a b t := by
  simp [zExpr, add_comm, add_left_comm, sub_eq_add_neg]
  ring

lemma zExpr_neg (a b : ℕ) (s : ZPair) : zExpr a b (-s) = - zExpr a b s := by
  simp [zExpr]
  ring

lemma zExpr_sub (a b : ℕ) (s t : ZPair) :
    zExpr a b (s - t) = zExpr a b s - zExpr a b t := by
  simp [zExpr]
  ring

/-- Multiplicative independence of `a` and `b`, in the equivalent logarithmic form. -/
def MultiplicativelyIndependent (a b : ℕ) : Prop :=
  ∀ p q : ℤ, zExpr a b (p, q) = 0 → p = 0 ∧ q = 0

/-- The real value `exp (z(p,q)) = b^q a^{-p}` as a complex number. -/
def expZ (a b : ℕ) (s : ZPair) : ℂ :=
  (Real.exp (zExpr a b s) : ℂ)

/-- Exponential of an integer-log expression. -/
lemma exp_zExpr_eq_zpow {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (s : ZPair) :
    Real.exp (zExpr a b s) = (b : ℝ) ^ (s.2) * (a : ℝ) ^ (-s.1) := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have h1 : (b : ℝ) ^ (s.2) = Real.exp ((s.2 : ℝ) * Real.log (b : ℝ)) := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos hbpos]
    congr 1
    ring
  have h2 : (a : ℝ) ^ (-s.1) = Real.exp ((-(s.1 : ℝ)) * Real.log (a : ℝ)) := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos hapos]
    congr 1
    push_cast
    ring
  rw [h1, h2, ← Real.exp_add]
  congr 1
  simp [zExpr]
  ring

lemma exp_zExpr_pos {a b : ℕ} (s : ZPair) : 0 < Real.exp (zExpr a b s) :=
  Real.exp_pos _

lemma expZ_ne_zero (a b : ℕ) (s : ZPair) : expZ a b s ≠ 0 := by
  simp [expZ]

lemma norm_expZ (a b : ℕ) (s : ZPair) :
    ‖expZ a b s‖ = Real.exp (zExpr a b s) := by
  have hpos : 0 ≤ Real.exp (zExpr a b s) := le_of_lt (exp_zExpr_pos s)
  simp [expZ]

/-- Logarithmic height of a rational number: log of the larger of numerator and
denominator in lowest terms (Powers.tex, below interp-1). -/
def ratLogHeight (x : ℚ) : ℝ :=
  Real.log (max |(x.num : ℝ)| (x.den : ℝ))

/-- The elementary power-division identity behind (interp-2). -/
lemma zpow_div_identity {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (s t : ZPair) (p q : ℤ) (hp : p = -(s.1 - t.1)) (hq : q = s.2 - t.2) :
    ((b : ℝ) ^ s.2 * (a : ℝ) ^ (-s.1)) /
      ((b : ℝ) ^ t.2 * (a : ℝ) ^ (-t.1)) =
        (a : ℝ) ^ p * (b : ℝ) ^ q := by
  have hapos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hden : ((b : ℝ) ^ t.2 * (a : ℝ) ^ (-t.1)) ≠ 0 := by positivity
  rw [div_eq_iff hden]
  have hs2 : s.2 = t.2 + q := by omega
  have hs1 : -s.1 = -t.1 + p := by omega
  rw [hs2, hs1, zpow_add₀ hbpos.ne', zpow_add₀ hapos.ne']
  ring

/-! ## Matveev's two-logarithm bound (interp-1)

`MatveevTwoLog a b` is the interface exposed for T2. -/
structure MatveevTwoLog (a b : ℕ) where
  C : ℝ
  C_pos : 0 < C
  lower_bound : ∀ (p q : ℤ) (M H : ℝ),
    1 ≤ M → 0 ≤ H → |(p : ℝ)| ≤ M → |(q : ℝ)| ≤ M →
    ∀ x : ℚ, 0 < (x : ℝ) → ratLogHeight x ≤ H →
      (a : ℝ) ^ p * (b : ℝ) ^ q * (x : ℝ) ≠ 1 →
        |(a : ℝ) ^ p * (b : ℝ) ^ q * (x : ℝ) - 1| ≥
          Real.exp (-(C * (1 + H) * Real.log (2 + M)))

/-- Separation of distinct `exp z(s)` for bounded exponent pairs and bounded `z`.
This is the assertion after (interp-3). -/
def ExpZSeparated (a b : ℕ) : Prop :=
  ∀ C0 : ℝ, 0 < C0 → ∃ C1 : ℝ, 0 < C1 ∧ ∃ N0 : ℝ, 1 ≤ N0 ∧
    ∀ N : ℝ, N0 ≤ N →
    ∀ s t : ZPair, s ≠ t →
      |(s.1 : ℝ)| ≤ C0 * N → |(s.2 : ℝ)| ≤ C0 * N →
      |(t.1 : ℝ)| ≤ C0 * N → |(t.2 : ℝ)| ≤ C0 * N →
      |zExpr a b s| ≤ C0 → |zExpr a b t| ≤ C0 →
        N ^ (-C1) ≤ |Real.exp (zExpr a b s) - Real.exp (zExpr a b t)|

lemma exp_neg_mul_log_eq_rpow {x c : ℝ} (hx : 0 < x) :
    Real.exp (-c * Real.log x) = x ^ (-c) := by
  rw [Real.rpow_def_of_pos hx]
  congr 1
  ring

/-- Derivation of `ExpZSeparated` from `MatveevTwoLog`. -/
theorem expZSeparated_of_matveev {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hind : MultiplicativelyIndependent a b) (hM : MatveevTwoLog a b) :
    ExpZSeparated a b := by
  intro C0 hC0
  let C := hM.C
  have hCpos : 0 < C := hM.C_pos
  let Bmax : ℝ := Real.exp C0 * (2 + 2 * C0) ^ C
  let N0 : ℝ := max 1 (max (1 / (2 * C0)) Bmax)
  have hN0 : 1 ≤ N0 := le_max_left _ _
  refine ⟨C + 1, by linarith, N0, hN0, ?_⟩
  intro N hN s t hst hs1 hs2 ht1 ht2 hzs hzt
  have hN1 : (1 : ℝ) ≤ N := le_trans (le_max_left _ _) hN
  have hNpos : 0 < N := lt_of_lt_of_le one_pos hN1
  have hC0pos : 0 < C0 := hC0
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hNlarge1 : 1 / (2 * C0) ≤ N :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hMpos : 1 ≤ 2 * C0 * N := by
    have h2 : 1 ≤ (2 * C0) * N := by
      calc (1 : ℝ) = (1 / (2 * C0)) * (2 * C0) := by field_simp
        _ ≤ N * (2 * C0) := by
            exact mul_le_mul_of_nonneg_right hNlarge1 (by positivity)
        _ = (2 * C0) * N := mul_comm _ _
    simpa [mul_assoc] using h2
  let p : ℤ := -(s.1 - t.1)
  let q : ℤ := s.2 - t.2
  have hpM : |(p : ℝ)| ≤ 2 * C0 * N := by
    have h1 : |(s.1 : ℝ) - (t.1 : ℝ)| ≤ |(s.1 : ℝ)| + |(t.1 : ℝ)| := abs_sub _ _
    have hp : (p : ℝ) = -((s.1 : ℝ) - (t.1 : ℝ)) := by simp [p]
    rw [hp, abs_neg]
    linarith
  have hqM : |(q : ℝ)| ≤ 2 * C0 * N := by
    have h1 : |(s.2 : ℝ) - (t.2 : ℝ)| ≤ |(s.2 : ℝ)| + |(t.2 : ℝ)| := abs_sub _ _
    have hq : (q : ℝ) = (s.2 : ℝ) - (t.2 : ℝ) := by simp [q]
    rw [hq]
    linarith
  have hpow_ne : (a : ℝ) ^ p * (b : ℝ) ^ q * ((1 : ℚ) : ℝ) ≠ 1 := by
    simp only [Rat.cast_one, mul_one]
    intro heq
    have hz : zExpr a b (s - t) = 0 := by
      have h1 : Real.exp (zExpr a b (s - t)) = 1 := by
        calc Real.exp (zExpr a b (s - t))
            = Real.exp (zExpr a b s - zExpr a b t) := by rw [zExpr_sub]
          _ = Real.exp (zExpr a b s) / Real.exp (zExpr a b t) := Real.exp_sub _ _
          _ = ((b : ℝ) ^ s.2 * (a : ℝ) ^ (-s.1)) /
                ((b : ℝ) ^ t.2 * (a : ℝ) ^ (-t.1)) := by
                rw [exp_zExpr_eq_zpow ha0 hb0, exp_zExpr_eq_zpow ha0 hb0]
          _ = (a : ℝ) ^ p * (b : ℝ) ^ q :=
                zpow_div_identity ha0 hb0 s t p q rfl rfl
          _ = 1 := heq
      exact (Real.exp_eq_one_iff _).mp h1
    have hst1 : (s - t).1 = 0 := (hind (s - t).1 (s - t).2 hz).1
    have hst2 : (s - t).2 = 0 := (hind (s - t).1 (s - t).2 hz).2
    have h1 : s.1 = t.1 := sub_eq_zero.mp hst1
    have h2 : s.2 = t.2 := sub_eq_zero.mp hst2
    exact hst (Prod.ext h1 h2)
  have hheight : ratLogHeight (1 : ℚ) ≤ 0 := by
    simp [ratLogHeight]
  have hlb := hM.lower_bound p q (2 * C0 * N) 0 hMpos (le_refl 0) hpM hqM 1
    (by norm_num) hheight hpow_ne
  have hrate : Real.exp (-C0) ≤ Real.exp (zExpr a b t) := by
    have h := abs_le.mp hzt
    exact Real.exp_le_exp.mpr h.1
  have hratio : Real.exp (zExpr a b s) - Real.exp (zExpr a b t)
      = Real.exp (zExpr a b t) * (Real.exp (zExpr a b s - zExpr a b t) - 1) := by
    rw [Real.exp_sub]
    field_simp [ne_of_gt (exp_zExpr_pos (a := a) (b := b) (s := t))]
  have hpow : Real.exp (zExpr a b s - zExpr a b t) =
      (a : ℝ) ^ p * (b : ℝ) ^ q := by
    calc Real.exp (zExpr a b s - zExpr a b t)
        = Real.exp (zExpr a b s) / Real.exp (zExpr a b t) := Real.exp_sub _ _
      _ = ((b : ℝ) ^ s.2 * (a : ℝ) ^ (-s.1)) /
            ((b : ℝ) ^ t.2 * (a : ℝ) ^ (-t.1)) := by
          rw [exp_zExpr_eq_zpow ha0 hb0, exp_zExpr_eq_zpow ha0 hb0]
      _ = (a : ℝ) ^ p * (b : ℝ) ^ q :=
          zpow_div_identity ha0 hb0 s t p q rfl rfl
  have hdiff : |Real.exp (zExpr a b s) - Real.exp (zExpr a b t)|
      = Real.exp (zExpr a b t) * |(a : ℝ) ^ p * (b : ℝ) ^ q - 1| := by
    rw [hratio, abs_mul, abs_of_pos (exp_zExpr_pos (a := a) (b := b) (s := t)), hpow]
  have hlb0 : Real.exp (-(C * (1 + 0) * Real.log (2 + 2 * C0 * N)))
      ≤ |(a : ℝ) ^ p * (b : ℝ) ^ q - 1| := by
    simpa [mul_one] using hlb
  have habs : Real.exp (-C0) * Real.exp (-(C * (1 + 0) * Real.log (2 + 2 * C0 * N)))
      ≤ |Real.exp (zExpr a b s) - Real.exp (zExpr a b t)| := by
    rw [hdiff]
    exact mul_le_mul hrate hlb0 (le_trans (by norm_num) (le_of_lt (Real.exp_pos _)))
      (le_of_lt (exp_zExpr_pos (a := a) (b := b) (s := t)))
  refine le_trans ?_ habs
  -- show N^{-(C+1)} ≤ exp(-C0) * exp(-C log(2+2*C0*N))
  have hle : C * (1 + 0) * Real.log (2 + 2 * C0 * N)
      ≤ C * Real.log ((2 + 2 * C0) * N) := by
    have hbase : 2 + 2 * C0 * N ≤ (2 + 2 * C0) * N := by
      nlinarith [hC0pos, hN1]
    have hlog : Real.log (2 + 2 * C0 * N) ≤ Real.log ((2 + 2 * C0) * N) :=
      Real.log_le_log (by positivity) hbase
    calc C * (1 + 0) * Real.log (2 + 2 * C0 * N)
        = C * Real.log (2 + 2 * C0 * N) := by ring
      _ ≤ C * Real.log ((2 + 2 * C0) * N) :=
          mul_le_mul_of_nonneg_left hlog (le_of_lt hCpos)
  have hlogmul : Real.log ((2 + 2 * C0) * N)
      = Real.log (2 + 2 * C0) + Real.log N := by
    rw [Real.log_mul (by positivity) (ne_of_gt hNpos)]
  let A : ℝ := 2 + 2 * C0
  have hApos : 0 < A := by positivity
  have hAexp : Real.exp (-(C * Real.log A)) = A ^ (-C) := by
    have h := exp_neg_mul_log_eq_rpow hApos (c := C)
    convert h using 2
    ring
  have hNexp : Real.exp (-(C * Real.log N)) = N ^ (-C) := by
    have h := exp_neg_mul_log_eq_rpow hNpos (c := C)
    convert h using 2
    ring
  have hexp2 : Real.exp (-(C * Real.log (A * N)))
      = A ^ (-C) * N ^ (-C) := by
    have hlogA : Real.log (A * N) = Real.log A + Real.log N :=
      Real.log_mul hApos.ne' hNpos.ne'
    rw [hlogA]
    have hsum : -(C * (Real.log A + Real.log N))
        = -(C * Real.log A) + -(C * Real.log N) := by ring
    rw [hsum, Real.exp_add, hAexp, hNexp]
  have hexp_ge : A ^ (-C) * N ^ (-C)
      ≤ Real.exp (-(C * (1 + 0) * Real.log (2 + 2 * C0 * N))) := by
    have hAeq : A = 2 + 2 * C0 := rfl
    rw [← hexp2]
    exact Real.exp_le_exp.mpr (neg_le_neg (by simpa [A] using hle))
  have hfactor : Real.exp (-C0) * A ^ (-C)
      = (Real.exp C0 * A ^ C)⁻¹ := by
    rw [Real.exp_neg, Real.rpow_neg hApos.le]
    rw [mul_inv]
  have hNbig : Real.exp C0 * A ^ C ≤ N := by
    have hB : Bmax = Real.exp C0 * A ^ C := rfl
    have h1 : Bmax ≤ max (1 / (2 * C0)) Bmax := le_max_right _ _
    have h2 : max (1 / (2 * C0)) Bmax ≤ N0 := le_max_right _ _
    exact hB ▸ le_trans h1 (le_trans h2 hN)
  have hconst : N ^ (-(C + 1))
      ≤ Real.exp (-C0) * A ^ (-C) * N ^ (-C) := by
    rw [hfactor]
    have hinv : N⁻¹ ≤ (Real.exp C0 * A ^ C)⁻¹ :=
      inv_anti₀ (by positivity) hNbig
    have hNpow : N ^ (-(C + 1)) = N ^ (-C) * N⁻¹ := by
      rw [show -(C + 1) = -C + (-1) by ring, Real.rpow_add hNpos]
      rw [Real.rpow_neg_one]
    rw [hNpow]
    have hposC : 0 ≤ N ^ (-C) := le_of_lt (Real.rpow_pos_of_pos hNpos _)
    calc N ^ (-C) * N⁻¹ ≤ N ^ (-C) * (Real.exp C0 * A ^ C)⁻¹ := by
          exact mul_le_mul_of_nonneg_left hinv hposC
      _ = (Real.exp C0 * A ^ C)⁻¹ * N ^ (-C) := by ring
  have hmul : Real.exp (-C0) * A ^ (-C) * N ^ (-C)
      ≤ Real.exp (-C0) * Real.exp (-(C * (1 + 0) * Real.log (2 + 2 * C0 * N))) := by
    have := mul_le_mul_of_nonneg_left hexp_ge (le_of_lt (Real.exp_pos (-C0)))
    calc Real.exp (-C0) * A ^ (-C) * N ^ (-C)
        = Real.exp (-C0) * (A ^ (-C) * N ^ (-C)) := by ring
      _ ≤ Real.exp (-C0) * Real.exp (-(C * (1 + 0) * Real.log (2 + 2 * C0 * N))) := this
  exact le_trans hconst hmul

/-! ## Data packages and bridge interfaces -/

/-- Integer bounds `L`, `B` and the polynomial degree bound `H = L + B` of (interp-4). -/
def interpL (A m : ℝ) : ℕ := Nat.ceil (A * m / Real.log m)
def interpB (A N m : ℝ) : ℕ := Nat.ceil (A * Real.log N / Real.log m)
def interpH (A N m : ℝ) : ℝ := (interpL A m : ℝ) + (interpB A N m : ℝ)

/-- A point of `G = ℂ² × ℂ^×`. -/
abbrev GPoint := ℤ × ℤ × ℂ

def gAdd (x y : GPoint) : GPoint :=
  (x.1 + y.1, x.2.1 + y.2.1, x.2.2 * y.2.2)

/-- `S^*_0 ∪ {(0,0,1)}` evaluated through a complex-valued function `γ`. -/
def GBase (S : Finset ZPair) (γ : ZPair → ℂ) : Set GPoint :=
  {g | g = (0, 0, 1) ∨ ∃ s ∈ S, g = (s.1, s.2, γ s)}

/-- `P` vanishes on the triple sums in `3S^*_0`. -/
def VanishesOnTripleSumsC (P : MvPolynomial (Fin 3) ℂ)
    (S : Finset ZPair) (γ : ZPair → ℂ) : Prop :=
  ∀ x y z : GPoint, x ∈ GBase S γ → y ∈ GBase S γ → z ∈ GBase S γ →
    let g := gAdd (gAdd x y) z
    MvPolynomial.eval (![(g.1 : ℂ), (g.2.1 : ℂ), g.2.2] : Fin 3 → ℂ) P = 0

/-- Embedded version of `VanishesOnTripleSumsC`. -/
def VanishesOnTripleSums {F : Type*} [Field F] (P : MvPolynomial (Fin 3) ℂ)
    (S : Finset ZPair) (β : ZPair → F) (ι : F →+* ℂ) : Prop :=
  VanishesOnTripleSumsC P S (fun s => ι (β s))

/-- The exponent pairs of `S` lie on a single affine line in `ℂ²`. -/
def OnAffineLine (S : Finset ZPair) : Prop :=
  ∃ v : ZPair, v ≠ (0, 0) ∧
    ∀ s ∈ S, ∀ t ∈ S,
      (s.1 - t.1) * v.2 = (s.2 - t.2) * v.1

/-- All arithmetic data of the interpolation problem of §4.1. -/
def InterpData (a b : ℕ) (C0 : ℝ) (D : ℕ) (N m K : ℝ)
    (F : Type*) [Field F] [NumberField F]
    (ι : F →+* ℂ) (S : Finset ZPair) (β : ZPair → F) : Prop :=
  0 < m ∧ 1 ≤ N ∧
  Module.finrank ℚ F ≤ D ∧
  (∀ s ∈ S, |(s.1 : ℝ)| ≤ C0 * N ∧ |(s.2 : ℝ)| ≤ C0 * N ∧
    |zExpr a b s| ≤ C0 ∧
    ‖ι (β s) - (Real.exp (zExpr a b s) : ℂ)‖ ≤
      Real.exp (-K * (m * Real.log N / Real.log m))) ∧
  (∀ s ∈ S, ∀ σ : F →+* ℂ, ‖σ (β s)‖ ≤ Real.exp (C0 * m)) ∧
  (∀ s ∈ S, ∃ (q : ℕ) (z : NumberField.RingOfIntegers F),
    0 < q ∧ (q : ℝ) ≤ Real.exp (C0 * m) ∧ (z : F) = (q : F) * β s)

/-- Restriction of interpolation data to a subset. -/
lemma InterpData.mono {a b : ℕ} {C0 : ℝ} {D : ℕ} {N m K : ℝ}
    {F : Type*} [Field F] [NumberField F] {ι : F →+* ℂ} {S S' : Finset ZPair}
    {β : ZPair → F} (h : InterpData a b C0 D N m K F ι S β) (hSS' : S' ⊆ S) :
    InterpData a b C0 D N m K F ι S' β := by
  rcases h with ⟨hm, hN, hdeg, hs, hall, hden⟩
  refine ⟨hm, hN, hdeg, fun s hs' => hs s (hSS' hs'), fun s hs' => hall s (hSS' hs'),
    fun s hs' => hden s (hSS' hs')⟩

/-- The interpolation condition is monotone in the accuracy parameter `K`. -/
lemma InterpData.of_le_K {a b : ℕ} {C0 : ℝ} {D : ℕ} {N m K K' : ℝ}
    {F : Type*} [Field F] [NumberField F] {ι : F →+* ℂ} {S : Finset ZPair}
    {β : ZPair → F} (h : InterpData a b C0 D N m K F ι S β)
    (hKK' : K' ≤ K) (hm1 : 1 < m) :
    InterpData a b C0 D N m K' F ι S β := by
  rcases h with ⟨hm, hN, hdeg, hs, hall, hden⟩
  have hU : 0 ≤ m * Real.log N / Real.log m := by
    apply div_nonneg
    · exact mul_nonneg (le_of_lt hm) (Real.log_nonneg hN)
    · exact le_of_lt (Real.log_pos hm1)
  refine ⟨hm, hN, hdeg, ?_, hall, hden⟩
  intro s hsS
  rcases hs s hsS with ⟨hs1, hs2, hzs, happrox⟩
  refine ⟨hs1, hs2, hzs, ?_⟩
  refine le_trans happrox ?_
  apply Real.exp_le_exp.mpr
  have := mul_le_mul_of_nonneg_right hKK' hU
  linarith

/-- Explicit bridge fields isolating the prerequisites T2, T3 and the
determinant/Taylor construction of §4.2. -/
structure InterpolationBridge (a b : ℕ) where
  matveev : MatveevTwoLog a b
  vanishing_poly :
    ∀ (C0 : ℝ) (D : ℕ) (ε : ℝ),
      0 < C0 → 0 < (D : ℝ) → 0 < ε →
      ∃ (A0 K0 N0 : ℝ), 0 < A0 ∧ 0 < K0 ∧ 1 ≤ N0 ∧
        ∀ (A K N m : ℝ),
          A0 ≤ A → A ^ (3 : ℕ) ≤ K → K0 ≤ K → N0 ≤ N →
          1 < m → (Real.log N) ^ 2 ≤ m →
          ∀ (F : Type) [Field F] [NumberField F]
            (ι : F →+* ℂ) (S : Finset ZPair) (β : ZPair → F),
            InterpData a b C0 D N m K F ι S β →
              ∃ P : MvPolynomial (Fin 3) ℂ,
                P ≠ 0 ∧ (P.totalDegree : ℝ) ≤ interpH A N m ∧
                VanishesOnTripleSums P S β ι
  collinear_extraction :
    ∀ (P : MvPolynomial (Fin 3) ℂ) (S : Finset ZPair) (γ : ZPair → ℂ) (H : ℝ),
      P ≠ 0 → (P.totalDegree : ℝ) ≤ H → 1 ≤ H →
      (∀ s ∈ S, γ s ≠ 0) →
      (∀ s ∈ S, ∀ t ∈ S, s ≠ t → ‖γ s‖ ≠ ‖γ t‖) →
      VanishesOnTripleSumsC P S γ →
      ∃ S' : Finset ZPair, S' ⊆ S ∧
        (S.card : ℝ) ≤ (S'.card : ℝ) * H ^ (3 : ℕ) ∧
        OnAffineLine S'
  collinear_bound :
    ∀ (C0 : ℝ) (D : ℕ) (ε : ℝ),
      0 < C0 → 0 < (D : ℝ) → 0 < ε →
      ∃ (A0 K0 N0 : ℝ), 0 < A0 ∧ 0 < K0 ∧ 1 ≤ N0 ∧
        ∀ (A K N m : ℝ),
          A0 ≤ A → A ^ (3 : ℕ) ≤ K → K0 ≤ K → N0 ≤ N →
          1 < m → (Real.log N) ^ 2 ≤ m →
          ∀ (F : Type) [Field F] [NumberField F]
            (ι : F →+* ℂ) (S : Finset ZPair) (β : ZPair → F),
            InterpData a b C0 D N m K F ι S β →
            OnAffineLine S →
            (∀ s ∈ S, ι (β s) ≠ 0) →
            (∀ s ∈ S, ∀ t ∈ S, s ≠ t → ‖ι (β s)‖ ≠ ‖ι (β t)‖) →
            ((S.card : ℝ) ≤ (interpH A N m) ^ (2 : ℕ))

/-! ## The interpolation count and its polynomial form -/

/-- Lower bound for `U = m log N / log m` in terms of `(log N)^2 / τ`. -/
lemma interp_U_ge {N m τ : ℝ} (hN : 1 < N) (hm : 1 < m)
    (hmτ : m ≤ N ^ τ) (hτ : 0 < τ) (hmlog : (Real.log N) ^ 2 ≤ m) :
    (Real.log N) ^ 2 / τ ≤ m * Real.log N / Real.log m := by
  have hxpos : 0 < Real.log N := Real.log_pos hN
  have hlogmpos : 0 < Real.log m := Real.log_pos hm
  have hmpos : 0 < m := by linarith
  have hlogm_le : Real.log m ≤ τ * Real.log N := by
    have h := Real.log_le_log hmpos hmτ
    rwa [Real.log_rpow (by linarith : 0 < N)] at h
  have hratio : 1 / τ ≤ Real.log N / Real.log m := by
    have h := mul_le_mul_of_nonneg_left hlogm_le
      (by positivity : (0 : ℝ) ≤ 1 / (τ * Real.log m))
    have hτl : 1 / (τ * Real.log m) * Real.log m = 1 / τ := by
      field_simp [ne_of_gt hτ, ne_of_gt hlogmpos]
    have hτr : 1 / (τ * Real.log m) * (τ * Real.log N) = Real.log N / Real.log m := by
      field_simp [ne_of_gt hτ, ne_of_gt hlogmpos]
    rw [hτl, hτr] at h
    exact h
  calc (Real.log N) ^ 2 / τ ≤ m / τ :=
        div_le_div_of_nonneg_right hmlog (le_of_lt hτ)
    _ = m * (1 / τ) := by ring
    _ ≤ m * (Real.log N / Real.log m) :=
        mul_le_mul_of_nonneg_left hratio (le_of_lt hmpos)
    _ = m * Real.log N / Real.log m := by ring

private lemma norm_complex_exp (a b : ℕ) (s : ZPair) :
    ‖(Real.exp (zExpr a b s) : ℂ)‖ = Real.exp (zExpr a b s) := by
  rw [Complex.norm_real]
  exact Real.norm_of_nonneg (le_of_lt (exp_zExpr_pos s))

private lemma norm_sub_exp_le {F : Type*} [Field F] {ι : F →+* ℂ}
    {a b : ℕ} {s : ZPair} {β : ZPair → F} {e : ℝ}
    (h : ‖ι (β s) - (Real.exp (zExpr a b s) : ℂ)‖ ≤ e) :
    |‖ι (β s)‖ - Real.exp (zExpr a b s)| ≤ e := by
  have h1 := abs_norm_sub_norm_le (ι (β s)) ((Real.exp (zExpr a b s) : ℂ))
  rw [norm_complex_exp] at h1
  exact h1.trans h

set_option maxHeartbeats 800000 in
/-- Polynomial form `|S| ≤ (L+B)^5` of the interpolation estimate. -/
theorem interp_card_le_poly {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hind : MultiplicativelyIndependent a b) (hbridge : InterpolationBridge a b)
    (C0 : ℝ) (D : ℕ) (ε : ℝ) (hC0 : 0 < C0) (hD : 0 < D) (hε : 0 < ε)
    (τ : ℝ) (hτ : 0 < τ) :
    ∃ (A K N0 : ℝ), 0 < A ∧ 0 < K ∧ 1 ≤ N0 ∧
      ∀ (N m : ℝ), N0 ≤ N → 1 < m → (Real.log N) ^ 2 ≤ m → m ≤ N ^ τ →
      ∀ (F : Type) [Field F] [NumberField F] (ι : F →+* ℂ)
        (S : Finset ZPair) (β : ZPair → F),
        InterpData a b C0 D N m K F ι S β →
        (S.card : ℝ) ≤ (interpH A N m) ^ (5 : ℕ) := by
  rcases hbridge.vanishing_poly C0 D ε hC0 (by exact_mod_cast hD) hε with
    ⟨Av, Kv, Nv, hAv, hKv, hNv, hvan⟩
  rcases hbridge.collinear_bound C0 D ε hC0 (by exact_mod_cast hD) hε with
    ⟨Ac, Kc, Nc, hAc, hKc, hNc, hcol⟩
  let A : ℝ := max 1 (max Av Ac)
  have hApos : 0 < A := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hAlev : Av ≤ A := le_trans (le_max_left _ _) (le_max_right _ _)
  have hAlec : Ac ≤ A := le_trans (le_max_right _ _) (le_max_right _ _)
  let K : ℝ := max (A ^ (3 : ℕ)) (max Kv Kc)
  have hKpos : 0 < K := lt_of_lt_of_le (pow_pos hApos 3) (le_max_left _ _)
  have hKA : A ^ (3 : ℕ) ≤ K := le_max_left _ _
  have hKvK : Kv ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKcK : Kc ≤ K := le_trans (le_max_right _ _) (le_max_right _ _)
  rcases expZSeparated_of_matveev ha hb hind hbridge.matveev C0 hC0 with
    ⟨C1, hC1, Nsep, hNsep, hsep⟩
  -- threshold on log N making the approximation errors tiny
  let x0 : ℝ := max 2 (max ((C0 + Real.log 4) * τ / K)
    ((C1 + Real.log 4) * τ / K))
  have hx02 : 2 ≤ x0 := le_max_left _ _
  let N0 : ℝ := max (max Nsep (max Nv Nc)) (Real.exp x0)
  have hN0 : 1 ≤ N0 := le_trans hNsep (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨A, K, N0, hApos, hKpos, hN0, ?_⟩
  intro N m hN_N0 hm1 hmlog hmτ F _ _ ι S β hdata
  have hNsepN : Nsep ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN_N0
  have hNvN : Nv ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hN_N0
  have hNcN : Nc ≤ N :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hN_N0
  have hexpN : Real.exp x0 ≤ N := le_trans (le_max_right _ _) hN_N0
  have hxge : x0 ≤ Real.log N := by
    have h := Real.log_le_log (Real.exp_pos x0) hexpN
    rwa [Real.log_exp] at h
  have hNgt1 : 1 < N := by
    have hx21 : (1 : ℝ) ≤ x0 := by linarith [hx02]
    have h2 : (2 : ℝ) ≤ Real.exp x0 := by
      calc (2 : ℝ) = 1 + 1 := by norm_num
        _ ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        _ ≤ Real.exp x0 := Real.exp_le_exp.mpr hx21
    linarith
  have hNpos : 0 < N := by linarith
  have hlogmpos : 0 < Real.log m := Real.log_pos hm1
  rcases hdata with ⟨hmpos, hNge1, hdeg, hindices, hall, hden⟩
  let U : ℝ := m * Real.log N / Real.log m
  have hUge : (Real.log N) ^ 2 / τ ≤ U :=
    interp_U_ge hNgt1 hm1 hmτ hτ hmlog
  let x : ℝ := Real.log N
  have hxpos : 0 < x := Real.log_pos hNgt1
  have hx1 : 1 ≤ x := by
    have : (2 : ℝ) ≤ x := le_trans hx02 hxge
    linarith
  -- the two large-log inequalities at the lower corner
  have hxa0 : (C0 + Real.log 4) * τ / K ≤ x :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxge
  have hxb0 : (C1 + Real.log 4) * τ / K ≤ x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hxge
  have hK_a : C0 + Real.log 4 ≤ x * K / τ := by
    have hmul := mul_le_mul_of_nonneg_right hxa0 (le_of_lt hKpos)
    have hleft : (C0 + Real.log 4) * τ / K * K = (C0 + Real.log 4) * τ := by
      field_simp [ne_of_gt hKpos]
    rw [hleft] at hmul
    have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hτ)
    have hleft2 : (C0 + Real.log 4) * τ / τ = C0 + Real.log 4 := by
      field_simp [ne_of_gt hτ]
    rwa [hleft2] at hdiv
  have hK_b : C1 + Real.log 4 ≤ x * K / τ := by
    have hmul := mul_le_mul_of_nonneg_right hxb0 (le_of_lt hKpos)
    have hleft : (C1 + Real.log 4) * τ / K * K = (C1 + Real.log 4) * τ := by
      field_simp [ne_of_gt hKpos]
    rw [hleft] at hmul
    have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hτ)
    have hleft2 : (C1 + Real.log 4) * τ / τ = C1 + Real.log 4 := by
      field_simp [ne_of_gt hτ]
    rwa [hleft2] at hdiv
  have hlog4pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hbig_C0 : C0 + Real.log 4 ≤ K * (x ^ 2 / τ) := by
    calc C0 + Real.log 4 ≤ (C0 + Real.log 4) * x := by nlinarith
      _ ≤ (x * K / τ) * x := mul_le_mul_of_nonneg_right hK_a (le_of_lt hxpos)
      _ = K * (x ^ 2 / τ) := by ring
  have hbig_C1 : C1 * x + Real.log 4 ≤ K * (x ^ 2 / τ) := by
    calc C1 * x + Real.log 4 ≤ (C1 + Real.log 4) * x := by nlinarith
      _ ≤ (x * K / τ) * x := mul_le_mul_of_nonneg_right hK_b (le_of_lt hxpos)
      _ = K * (x ^ 2 / τ) := by ring
  have hKUge_A : C0 + Real.log 4 ≤ K * U :=
    le_trans hbig_C0 (mul_le_mul_of_nonneg_left hUge (le_of_lt hKpos))
  have hKUge_B : C1 * x + Real.log 4 ≤ K * U :=
    le_trans hbig_C1 (mul_le_mul_of_nonneg_left hUge (le_of_lt hKpos))
  -- the error bound in terms of `N ^ (-C1)` and of `exp (-C0)`
  have herr_C1 : 2 * Real.exp (-K * U) < N ^ (-C1) := by
    have h1 : Real.exp (-K * U) ≤ Real.exp (-(C1 * x + Real.log 4)) :=
      Real.exp_le_exp.mpr (by linarith [hKUge_B])
    have h2 : Real.exp (-(C1 * x + Real.log 4))
        = Real.exp (-C1 * x) * Real.exp (-Real.log 4) := by
      rw [show -(C1 * x + Real.log 4) = (-C1 * x) + (-Real.log 4) by ring,
        Real.exp_add]
    have h3 : Real.exp (-C1 * x) = N ^ (-C1) := by
      have h := exp_neg_mul_log_eq_rpow hNpos (c := C1) (x := N)
      simpa [x, mul_comm] using h
    have h4 : Real.exp (-Real.log 4) = (1 : ℝ) / 4 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
      norm_num
    have h5 : Real.exp (-K * U) ≤ N ^ (-C1) / 4 := by
      have h6 : Real.exp (-(C1 * x + Real.log 4)) = N ^ (-C1) / 4 := by
        rw [h2, h3, h4]
        ring
      linarith [h1, h6]
    have hposN : 0 < N ^ (-C1) := Real.rpow_pos_of_pos hNpos _
    linarith
  have herr_C0 : Real.exp (-K * U) < Real.exp (-C0) := by
    have h1 : Real.exp (-K * U) ≤ Real.exp (-(C0 + Real.log 4)) :=
      Real.exp_le_exp.mpr (by linarith [hKUge_A])
    have h2 : Real.exp (-(C0 + Real.log 4)) < Real.exp (-C0) := by
      apply Real.exp_lt_exp.mpr
      linarith
    exact lt_of_le_of_lt h1 h2
  -- nonzero third coordinates and pairwise distinct moduli
  have hnonzero : ∀ s ∈ S, ι (β s) ≠ 0 := by
    intro s hs hzero
    rcases hindices s hs with ⟨hs1, hs2, hzs, happrox⟩
    have hnorm0 : ‖ι (β s)‖ = 0 := by rw [hzero, norm_zero]
    have hclose : |‖ι (β s)‖ - Real.exp (zExpr a b s)| ≤ Real.exp (-K * U) :=
      norm_sub_exp_le (ι := ι) (β := β) happrox
    have hzlow : Real.exp (-C0) ≤ Real.exp (zExpr a b s) := by
      have h := abs_le.mp hzs
      exact Real.exp_le_exp.mpr h.1
    have hle : Real.exp (zExpr a b s) ≤ Real.exp (-K * U) := by
      calc Real.exp (zExpr a b s)
          = |0 - Real.exp (zExpr a b s)| := by rw [zero_sub, abs_neg, abs_of_pos (exp_zExpr_pos _)]
        _ = |‖ι (β s)‖ - Real.exp (zExpr a b s)| := by rw [hnorm0]
        _ ≤ Real.exp (-K * U) := hclose
    linarith [herr_C0]
  have hdistinct : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ‖ι (β s)‖ ≠ ‖ι (β t)‖ := by
    intro s hs t ht hst heqnorm
    rcases hindices s hs with ⟨hs1, hs2, hzs, happrox_s⟩
    rcases hindices t ht with ⟨ht1, ht2, hzt, happrox_t⟩
    have hsepst : N ^ (-C1) ≤
        |Real.exp (zExpr a b s) - Real.exp (zExpr a b t)| :=
      hsep N hNsepN s t hst hs1 hs2 ht1 ht2 hzs hzt
    have hclose_s : |‖ι (β s)‖ - Real.exp (zExpr a b s)| ≤ Real.exp (-K * U) :=
      norm_sub_exp_le (ι := ι) (β := β) happrox_s
    have hclose_t : |‖ι (β t)‖ - Real.exp (zExpr a b t)| ≤ Real.exp (-K * U) :=
      norm_sub_exp_le (ι := ι) (β := β) happrox_t
    have hs' : |Real.exp (zExpr a b s) - ‖ι (β s)‖| ≤ Real.exp (-K * U) := by
      rwa [abs_sub_comm]
    have hmid : |‖ι (β s)‖ - ‖ι (β t)‖| = 0 := by rw [heqnorm, sub_self, abs_zero]
    have hupper : |Real.exp (zExpr a b s) - Real.exp (zExpr a b t)|
        ≤ 2 * Real.exp (-K * U) := by
      have t1 := abs_sub_le (Real.exp (zExpr a b s)) (‖ι (β s)‖)
        (Real.exp (zExpr a b t))
      have t2 := abs_sub_le (‖ι (β s)‖) (‖ι (β t)‖) (Real.exp (zExpr a b t))
      have h2 : |‖ι (β s)‖ - Real.exp (zExpr a b t)| ≤ Real.exp (-K * U) := by
        rw [hmid] at t2
        linarith [t2, hclose_t]
      linarith [t1, hs', h2]
    have : N ^ (-C1) ≤ 2 * Real.exp (-K * U) := le_trans hsepst hupper
    linarith [herr_C1]
  -- the auxiliary polynomial and the zero estimate
  obtain ⟨P, hPne, hPdeg, hPvan⟩ :=
    hvan A K N m hAlev hKA hKvK hNvN hm1 hmlog F ι S β ⟨hmpos, hNge1, hdeg, hindices, hall, hden⟩
  have hH1 : 1 ≤ interpH A N m := by
    have hLpos : 0 < interpL A m := by
      rw [interpL]
      apply Nat.ceil_pos.mpr
      exact div_pos (mul_pos hApos (by linarith)) hlogmpos
    have hL1 : (1 : ℝ) ≤ (interpL A m : ℝ) := by exact_mod_cast hLpos
    have hB0 : (0 : ℝ) ≤ (interpB A N m : ℝ) := Nat.cast_nonneg _
    unfold interpH
    linarith
  rcases hbridge.collinear_extraction P S (fun s => ι (β s)) (interpH A N m)
      hPne hPdeg hH1 hnonzero hdistinct hPvan with ⟨S', hS'S, hcardS, hline⟩
  have hdata' : InterpData a b C0 D N m K F ι S' β :=
    ⟨hmpos, hNge1, hdeg, fun s hs' => hindices s (hS'S hs'),
      fun s hs' => hall s (hS'S hs'), fun s hs' => hden s (hS'S hs')⟩
  have hnonzero' : ∀ s ∈ S', ι (β s) ≠ 0 :=
    fun s hs' => hnonzero s (hS'S hs')
  have hdistinct' : ∀ s ∈ S', ∀ t ∈ S', s ≠ t → ‖ι (β s)‖ ≠ ‖ι (β t)‖ :=
    fun s hs' t ht' hst => hdistinct s (hS'S hs') t (hS'S ht') hst
  have hcardS' : (S'.card : ℝ) ≤ (interpH A N m) ^ (2 : ℕ) :=
    hcol A K N m hAlec hKA hKcK hNcN hm1 hmlog F ι S' β hdata' hline hnonzero' hdistinct'
  calc (S.card : ℝ) ≤ (S'.card : ℝ) * (interpH A N m) ^ (3 : ℕ) := hcardS
    _ ≤ (interpH A N m) ^ (2 : ℕ) * (interpH A N m) ^ (3 : ℕ) := by
        exact mul_le_mul_of_nonneg_right hcardS' (pow_nonneg (by linarith) 3)
    _ = (interpH A N m) ^ (5 : ℕ) := by ring

private lemma interpH_le_two_mul_of {A N X m : ℝ} (hA : 0 ≤ A)
    (hN1 : 1 ≤ N) (hm1 : 1 < m) (hlogm1 : 1 ≤ Real.log m)
    (hmX : m ≤ X) (hlogNX : Real.log N ≤ X) :
    interpH A N m ≤ 2 * (A + 1) * X := by
  have hmpos : 0 < m := by linarith
  have hlogmpos : 0 < Real.log m := by linarith
  have hlogNnonneg : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hLnonneg : 0 ≤ A * m / Real.log m := by positivity
  have hBnonneg : 0 ≤ A * Real.log N / Real.log m := by
    exact div_nonneg (mul_nonneg hA hlogNnonneg) (le_of_lt hlogmpos)
  have hLlt : (interpL A m : ℝ) < A * m / Real.log m + 1 := by
    unfold interpL
    exact Nat.ceil_lt_add_one hLnonneg
  have hBlt : (interpB A N m : ℝ) < A * Real.log N / Real.log m + 1 := by
    unfold interpB
    exact Nat.ceil_lt_add_one hBnonneg
  have hmlog_le : m / Real.log m ≤ X := by
    rw [div_le_iff₀ hlogmpos]
    have : m ≤ X * Real.log m := by
      calc m ≤ X := hmX
        _ = X * 1 := (mul_one X).symm
        _ ≤ X * Real.log m := mul_le_mul_of_nonneg_left hlogm1 (by linarith)
    exact this
  have hL_le : A * m / Real.log m ≤ A * X := by
    have := mul_le_mul_of_nonneg_left hmlog_le hA
    calc A * m / Real.log m = A * (m / Real.log m) := by ring
      _ ≤ A * X := this
  have hB_le : A * Real.log N / Real.log m ≤ A * X := by
    have hratio : Real.log N / Real.log m ≤ X := by
      rw [div_le_iff₀ hlogmpos]
      have : Real.log N ≤ X * Real.log m := by
        calc Real.log N ≤ X := hlogNX
          _ = X * 1 := (mul_one X).symm
          _ ≤ X * Real.log m := mul_le_mul_of_nonneg_left hlogm1 (by linarith)
      exact this
    have := mul_le_mul_of_nonneg_left hratio hA
    calc A * Real.log N / Real.log m = A * (Real.log N / Real.log m) := by ring
      _ ≤ A * X := this
  have hL_bound : (interpL A m : ℝ) ≤ (A + 1) * X := by
    have h1 : (interpL A m : ℝ) ≤ A * X + 1 := by linarith
    have h2 : A * X + 1 ≤ (A + 1) * X := by
      calc A * X + 1 ≤ A * X + X := by linarith
        _ = (A + 1) * X := by ring
    linarith
  have hB_bound : (interpB A N m : ℝ) ≤ (A + 1) * X := by
    have h1 : (interpB A N m : ℝ) ≤ A * X + 1 := by linarith
    have h2 : A * X + 1 ≤ (A + 1) * X := by
      calc A * X + 1 ≤ A * X + X := by linarith
        _ = (A + 1) * X := by ring
    linarith
  unfold interpH
  linarith

private lemma interpH_le_two_mul_rpow {A N m τ : ℝ} (hA : 0 ≤ A)
    (hN : 1 ≤ N) (hm1 : 1 < m) (hlogm1 : 1 ≤ Real.log m)
    (hmle : m ≤ N ^ τ) (hlogNle : Real.log N ≤ N ^ τ) (_hτ : 0 ≤ τ) :
    interpH A N m ≤ 2 * (A + 1) * N ^ τ :=
  interpH_le_two_mul_of hA hN hm1 hlogm1 hmle hlogNle

set_option maxHeartbeats 800000 in
/-- Main interpolation estimate `|S| < N ^ ε` of §4.1. -/
theorem interp_main {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hind : MultiplicativelyIndependent a b) (hbridge : InterpolationBridge a b)
    (C0 : ℝ) (D : ℕ) (ε : ℝ) (hC0 : 0 < C0) (hD : 0 < D) (hε : 0 < ε) :
    ∀ τ : ℝ, 0 < τ → τ ≤ ε / 100 → τ ≤ 1 / 100 →
      ∃ (K0 N0 : ℝ), 0 < K0 ∧ 1 ≤ N0 ∧
        ∀ (N m : ℝ), N0 ≤ N → 1 < m → (Real.log N) ^ 2 ≤ m → m ≤ N ^ τ →
        ∀ (K : ℝ), K0 ≤ K →
        ∀ (F : Type) [Field F] [NumberField F] (ι : F →+* ℂ)
          (S : Finset ZPair) (β : ZPair → F),
          InterpData a b C0 D N m K F ι S β →
          (S.card : ℝ) < N ^ ε := by
  intro τ hτ hτε hτ1
  rcases interp_card_le_poly ha hb hind hbridge C0 D ε hC0 hD hε τ hτ with
    ⟨A, K0, Nb, hApos, hK0pos, hNb, hcard⟩
  let δ : ℝ := ε - 5 * τ
  have hδpos : 0 < δ := by
    have h5τ : 5 * τ ≤ 5 * (ε / 100) := by
      exact mul_le_mul_of_nonneg_left hτε (by norm_num)
    dsimp [δ]
    linarith
  have hHnonneg_const : 0 ≤ 2 * (A + 1) := by
    have : 0 < A + 1 := by linarith
    positivity
  let C : ℝ := (2 * (A + 1)) ^ (5 : ℕ)
  have hCnonneg : 0 ≤ C := by
    dsimp [C]
    exact pow_nonneg hHnonneg_const 5
  -- an eventual log bound and an eventual power lower bound
  have hlog_event : ∀ᶠ x : ℝ in atTop, Real.log x ≤ x ^ τ := by
    have hO := Asymptotics.isLittleO_iff.mp
      (isLittleO_log_rpow_atTop (show 0 < τ / 2 by linarith))
      (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [hO, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
    have hlog_nonneg : 0 ≤ Real.log x := Real.log_nonneg hx1
    have hpow_nonneg : 0 ≤ x ^ (τ / 2) := Real.rpow_nonneg (by linarith) _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlog_nonneg,
      abs_of_nonneg hpow_nonneg, one_mul] at hx
    calc Real.log x ≤ x ^ (τ / 2) := hx
      _ ≤ x ^ τ := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  obtain ⟨alog, halog⟩ := Filter.eventually_atTop.mp hlog_event
  obtain ⟨apow, hapow⟩ := Filter.tendsto_atTop_atTop.mp
    (tendsto_rpow_atTop hδpos) (C + 1)
  let N0 : ℝ := max (max (max Nb alog) apow) (max (Real.exp 2) 1)
  have hN0 : 1 ≤ N0 := by
    dsimp [N0]
    have h1 : (1 : ℝ) ≤ max (Real.exp 2) 1 := le_max_right _ _
    exact le_trans h1 (le_max_right _ _)
  refine ⟨K0, N0, hK0pos, hN0, ?_⟩
  intro N m hN_N0 hm1 hmlog hmτ K hK0K F _ _ ι S β hdata
  have hNbN : Nb ≤ N := by
    dsimp [N0] at hN_N0
    have h1 : Nb ≤ max Nb alog := le_max_left _ _
    have h2 : max Nb alog ≤ max (max Nb alog) apow := le_max_left _ _
    have h3 : max (max Nb alog) apow ≤ max (max (max Nb alog) apow) (max (Real.exp 2) 1) :=
      le_max_left _ _
    exact le_trans (le_trans (le_trans h1 h2) h3) hN_N0
  have halogN : alog ≤ N := by
    dsimp [N0] at hN_N0
    have h1 : alog ≤ max Nb alog := le_max_right _ _
    have h2 : max Nb alog ≤ max (max Nb alog) apow := le_max_left _ _
    have h3 : max (max Nb alog) apow ≤ max (max (max Nb alog) apow) (max (Real.exp 2) 1) :=
      le_max_left _ _
    exact le_trans (le_trans (le_trans h1 h2) h3) hN_N0
  have hapowN : apow ≤ N := by
    dsimp [N0] at hN_N0
    have h1 : apow ≤ max (max Nb alog) apow := le_max_right _ _
    have h2 : max (max Nb alog) apow ≤ max (max (max Nb alog) apow) (max (Real.exp 2) 1) :=
      le_max_left _ _
    exact le_trans (le_trans h1 h2) hN_N0
  have hexp2N : Real.exp 2 ≤ N := by
    dsimp [N0] at hN_N0
    have h1 : Real.exp 2 ≤ max (Real.exp 2) 1 := le_max_left _ _
    have h2 : max (Real.exp 2) 1 ≤ max (max (max Nb alog) apow) (max (Real.exp 2) 1) :=
      le_max_right _ _
    exact le_trans (le_trans h1 h2) hN_N0
  have hNge1 : 1 ≤ N := le_trans hN0 hN_N0
  have hNpos : 0 < N := by linarith
  have hlogN2 : 2 ≤ Real.log N := by
    have := Real.log_le_log (Real.exp_pos 2) hexp2N
    rwa [Real.log_exp] at this
  have hlogN_nonneg : 0 ≤ Real.log N := by linarith
  have hlogN_le : Real.log N ≤ N ^ τ := halog N halogN
  have hlogm1 : 1 ≤ Real.log m := by
    have h4m : (4 : ℝ) ≤ m := by
      have h4log : (4 : ℝ) ≤ (Real.log N) ^ 2 := by nlinarith
      linarith
    have hexp1m : Real.exp 1 ≤ m := by
      have he1 : Real.exp 1 ≤ 4 := le_of_lt (lt_trans Real.exp_one_lt_three (by norm_num))
      linarith
    have := Real.log_le_log (Real.exp_pos 1) hexp1m
    rwa [Real.log_exp] at this
  have hNτ1 : 1 ≤ N ^ τ := Real.one_le_rpow hNge1 (le_of_lt hτ)
  -- apply the polynomial bound at the smaller accuracy parameter `K0`
  have hdata0 : InterpData a b C0 D N m K0 F ι S β :=
    hdata.of_le_K hK0K hm1
  have hcard_bound : (S.card : ℝ) ≤ (interpH A N m) ^ (5 : ℕ) :=
    hcard N m hNbN hm1 hmlog hmτ F ι S β hdata0
  have hHle : interpH A N m ≤ 2 * (A + 1) * N ^ τ :=
    interpH_le_two_mul_rpow (le_of_lt hApos) hNge1 hm1 hlogm1 hmτ hlogN_le (le_of_lt hτ)
  have hHnonneg : 0 ≤ interpH A N m := by
    unfold interpH
    exact add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hpow_bound : (interpH A N m) ^ (5 : ℕ) ≤ C * N ^ (5 * τ) := by
    calc (interpH A N m) ^ (5 : ℕ)
        ≤ (2 * (A + 1) * N ^ τ) ^ (5 : ℕ) :=
          pow_le_pow_left₀ hHnonneg hHle 5
      _ = C * (N ^ τ) ^ (5 : ℕ) := by
          dsimp [C]
          rw [mul_pow]
      _ = C * N ^ (5 * τ) := by
          congr 1
          rw [← Real.rpow_mul_natCast (le_of_lt hNpos) τ 5]
          ring_nf
  have hC_lt : C < N ^ δ := by
    have htarget : C + 1 ≤ N ^ δ := hapow N hapowN
    linarith
  have hN5pos : 0 < N ^ (5 * τ) := Real.rpow_pos_of_pos hNpos _
  have hfinal_lt : C * N ^ (5 * τ) < N ^ ε := by
    have h1 : C * N ^ (5 * τ) < N ^ δ * N ^ (5 * τ) :=
      mul_lt_mul_of_pos_right hC_lt hN5pos
    have h2 : N ^ δ * N ^ (5 * τ) = N ^ ε := by
      rw [← Real.rpow_add hNpos]
      congr 1
      dsimp [δ]
      ring
    linarith
  exact lt_of_le_of_lt (le_trans hcard_bound hpow_bound) hfinal_lt

/-- Explicit rational (`D = 1`) polynomial bound used in §25.2: for
`(log R)^3 ≤ m ≤ R^(1/100)` the interpolation count is at most `(L+B)^5 ≤ m^7`. -/
theorem interp_poly_bound_rational {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hind : MultiplicativelyIndependent a b) (hbridge : InterpolationBridge a b)
    (C0 : ℝ) (hC0 : 0 < C0) :
    ∃ (A K0 R0 : ℝ), 0 < A ∧ 0 < K0 ∧ 1 ≤ R0 ∧
      ∀ (R m K : ℝ), R0 ≤ R → (Real.log R) ^ 3 ≤ m →
        m ≤ R ^ (1 / 100 : ℝ) → K0 ≤ K →
        ∀ (ι : ℚ →+* ℂ) (S : Finset ZPair) (β : ZPair → ℚ),
          InterpData a b C0 1 R m K ℚ ι S β →
          (S.card : ℝ) ≤ (interpH A R m) ^ (5 : ℕ) ∧
          (S.card : ℝ) ≤ m ^ (7 : ℕ) := by
  rcases interp_card_le_poly ha hb hind hbridge C0 1 1 hC0 (by norm_num) (by norm_num)
      (1 / 100 : ℝ) (by norm_num) with
    ⟨A, Kc, Nc, hApos, hKcpos, hNc1, hcard⟩
  let R0 : ℝ := max Nc (Real.exp (2 * (A + 1)))
  have hR0ge1 : 1 ≤ R0 := le_trans hNc1 (le_max_left _ _)
  refine ⟨A, Kc, R0, hApos, hKcpos, hR0ge1, ?_⟩
  intro R m K hR_R0 hm_cube hm_Rpow hK_Kc ι S β hdata
  have hR_Nc : Nc ≤ R := le_trans (le_max_left _ _) hR_R0
  have hR_exp : Real.exp (2 * (A + 1)) ≤ R := le_trans (le_max_right _ _) hR_R0
  have hRge1 : 1 ≤ R := le_trans hR0ge1 hR_R0
  have hRpos : 0 < R := by linarith
  have hlogR_ge : 2 * (A + 1) ≤ Real.log R := by
    have := Real.log_le_log (Real.exp_pos (2 * (A + 1))) hR_exp
    rwa [Real.log_exp] at this
  have hlogR_ge1 : 1 ≤ Real.log R := by linarith
  have hlogR_ge2 : 2 ≤ Real.log R := by linarith
  have h2cube : (2 : ℝ) ^ (3 : ℕ) ≤ (Real.log R) ^ (3 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) hlogR_ge2 3
  have hcube8 : (8 : ℝ) ≤ (Real.log R) ^ (3 : ℕ) := by
    have h2cube' : (2 : ℝ) ^ (3 : ℕ) = 8 := by norm_num
    linarith
  have hm1 : 1 < m := by linarith
  have hmlog : (Real.log R) ^ 2 ≤ m := by
    have hsq : (Real.log R) ^ 2 ≤ (Real.log R) ^ 3 :=
      pow_le_pow_right₀ hlogR_ge1 (by norm_num : (2 : ℕ) ≤ 3)
    linarith
  have hlogm1 : 1 ≤ Real.log m := by
    have hexp1m : Real.exp 1 ≤ m := by
      have := Real.exp_one_lt_three
      linarith
    have := Real.log_le_log (Real.exp_pos 1) hexp1m
    rwa [Real.log_exp] at this
  have hlogR_le_cube : Real.log R ≤ (Real.log R) ^ 3 := by
    have h := pow_le_pow_right₀ hlogR_ge1 (show (1 : ℕ) ≤ 3 by norm_num)
    simpa using h
  have hlogR_le_m : Real.log R ≤ m := le_trans hlogR_le_cube hm_cube
  have hlogR_le_Rpow : Real.log R ≤ R ^ (1 / 100 : ℝ) := le_trans hlogR_le_m hm_Rpow
  have hdata0 : InterpData a b C0 1 R m Kc ℚ ι S β :=
    hdata.of_le_K hK_Kc hm1
  have hcard0 : (S.card : ℝ) ≤ (interpH A R m) ^ (5 : ℕ) :=
    hcard R m hR_Nc hm1 hmlog hm_Rpow ℚ ι S β hdata0
  have hHnonneg : 0 ≤ interpH A R m := by
    unfold interpH
    exact add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hHle_rpow : interpH A R m ≤ 2 * (A + 1) * R ^ (1 / 100 : ℝ) :=
    interpH_le_two_mul_rpow (le_of_lt hApos) hRge1 hm1 hlogm1 hm_Rpow hlogR_le_Rpow
      (by norm_num)
  have hHle_m : interpH A R m ≤ 2 * (A + 1) * m :=
    interpH_le_two_mul_of (le_of_lt hApos) hRge1 hm1
      hlogm1 (le_refl m) hlogR_le_m
  have hTpos : 0 ≤ 2 * (A + 1) := by linarith
  have hT1 : 1 ≤ 2 * (A + 1) := by linarith
  have hTcube_le_m : (2 * (A + 1)) ^ (3 : ℕ) ≤ m := by
    have h := pow_le_pow_left₀ hTpos hlogR_ge 3
    exact le_trans h hm_cube
  have hT5_le_m2 : (2 * (A + 1)) ^ (5 : ℕ) ≤ m ^ 2 := by
    calc (2 * (A + 1)) ^ (5 : ℕ)
        ≤ (2 * (A + 1)) ^ (6 : ℕ) :=
          pow_le_pow_right₀ hT1 (by norm_num : (5 : ℕ) ≤ 6)
      _ = ((2 * (A + 1)) ^ (3 : ℕ)) ^ (2 : ℕ) := by ring
      _ ≤ m ^ 2 := pow_le_pow_left₀ (pow_nonneg hTpos 3) hTcube_le_m 2
  have hpow_m : (interpH A R m) ^ (5 : ℕ) ≤ m ^ (7 : ℕ) := by
    calc (interpH A R m) ^ (5 : ℕ)
        ≤ (2 * (A + 1) * m) ^ (5 : ℕ) :=
          pow_le_pow_left₀ hHnonneg hHle_m 5
      _ = (2 * (A + 1)) ^ (5 : ℕ) * m ^ (5 : ℕ) := by
          rw [mul_pow]
      _ ≤ m ^ 2 * m ^ (5 : ℕ) :=
          mul_le_mul_of_nonneg_right hT5_le_m2 (pow_nonneg (by linarith) 5)
      _ = m ^ (7 : ℕ) := by ring
  exact ⟨hcard0, le_trans hcard0 hpow_m⟩

end Erdos124.Paper
