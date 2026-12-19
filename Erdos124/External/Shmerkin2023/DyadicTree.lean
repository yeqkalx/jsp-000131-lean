import Mathlib

/-!
# Dyadic grids and uniform trees in `ℝ^l`

This file sets up the discretized setting of Shmerkin (2023), *Inverse theorems for
discretized sums and `L^q` norms of convolutions in `ℝ^d`*, for an arbitrary fixed
dimension `l : ℕ`.

We identify the fine grid `2^{-m} ℤ^l ∩ [0,1)^l` with the finite abelian group
`Grid l m = Fin l → ZMod (2^m)`.  Cubes at coarser levels are indexed by integer
vectors through the first `k` binary digits of the grid coordinates.

The file provides the basic definitions (dyadic measures, discrete `L^q` norms,
convolution, branching, uniformity) together with the combinatorial uniformization
lemmas (Shmerkin, Lemmas 2.1--2.5).
-/

open Finset
open scoped BigOperators Pointwise

noncomputable section

namespace Shmerkin2023

/-! ## The grid, measures and convolution -/

/-- The ambient Euclidean space `ℝ^l`. -/
abbrev Vec (l : ℕ) := EuclideanSpace ℝ (Fin l)

/-- The fine dyadic grid `2^{-m} ℤ^l ∩ [0,1)^l`, identified with `(ℤ / 2^m ℤ)^l`. -/
abbrev Grid (l m : ℕ) := Fin l → ZMod (2 ^ m)

/-- The canonical representant of a grid point in `[0,1)^l`. -/
def Grid.toVec {l m : ℕ} (x : Grid l m) : Vec l :=
  WithLp.toLp 2 (fun i => ((x i).val : ℝ) / (2 : ℝ) ^ m)

@[simp]
theorem Grid.toVec_apply {l m : ℕ} (x : Grid l m) (i : Fin l) :
    Grid.toVec x i = ((x i).val : ℝ) / (2 : ℝ) ^ m := rfl

/-- A `2^{-m}`-measure in the sense of Shmerkin, Definition 1.1. -/
structure IsDyadicMeasure {l m : ℕ} (μ : Grid l m → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ μ x
  sum_eq_one : ∑ x, μ x = 1

/-- The discrete `L^q` norm power `∑_x μ(x)^q`. -/
def discLq {l m : ℕ} (μ : Grid l m → ℝ) (q : ℝ) : ℝ :=
  ∑ x, μ x ^ q

/-- The discrete `L^q` norm `‖μ‖_q`. -/
def lqNorm {l m : ℕ} (μ : Grid l m → ℝ) (q : ℝ) : ℝ :=
  (discLq μ q) ^ (1 / q)

/-- The `q`-mass of a restriction: `‖μ|_A‖_q^q = ∑_{x ∈ A} μ(x)^q`. -/
def restrictLq {l m : ℕ} (μ : Grid l m → ℝ) (A : Finset (Grid l m)) (q : ℝ) : ℝ :=
  ∑ x ∈ A, μ x ^ q

/-- The total mass of a subset. -/
def mass {l m : ℕ} (μ : Grid l m → ℝ) (A : Finset (Grid l m)) : ℝ :=
  ∑ x ∈ A, μ x

/-- Convolution of two grid laws on the torus `(ℤ / 2^m ℤ)^l`. -/
def conv {l m : ℕ} (μ ν : Grid l m → ℝ) (x : Grid l m) : ℝ :=
  ∑ y : Grid l m, μ y * ν (x - y)

/-- Support of a nonnegative grid measure. -/
def support {l m : ℕ} (μ : Grid l m → ℝ) : Finset (Grid l m) :=
  univ.filter (fun x => 0 < μ x)

lemma mem_support {l m : ℕ} {μ : Grid l m → ℝ} {x : Grid l m} :
    x ∈ support μ ↔ 0 < μ x := by
  simp [support]

/-! ## Dyadic cubes and their indices -/

/-- Cube index at level `k ≤ m` of a fine grid point: the first `k` binary digits of
each coordinate. -/
def cubeIndex {l : ℕ} (m k : ℕ) (x : Grid l m) : Fin l → ℕ :=
  fun i => (x i).val / 2 ^ (m - k)

/-- Coarsening of a cube index from level `k'` to level `k ≤ k'`. -/
def parentIndex {l : ℕ} (k k' : ℕ) (J : Fin l → ℕ) : Fin l → ℕ :=
  fun i => J i / 2 ^ (k' - k)

/-- The cubes at level `k` meeting a `2^{-m}`-set `A`. -/
def cubes {l : ℕ} (m k : ℕ) (A : Finset (Grid l m)) : Finset (Fin l → ℕ) :=
  A.image (cubeIndex m k)

/-- The dyadic covering number `|A|_{2^{-k}}`. -/
def coverNumber {l : ℕ} (m k : ℕ) (A : Finset (Grid l m)) : ℕ :=
  (cubes m k A).card

lemma cubeIndex_lt {l : ℕ} {m k : ℕ} (hkm : k ≤ m) (x : Grid l m) (i : Fin l) :
    cubeIndex m k x i < 2 ^ k := by
  unfold cubeIndex
  have hv : (x i).val < 2 ^ m := ZMod.val_lt _
  have hmul : 2 ^ m = 2 ^ (m - k) * 2 ^ k := by
    rw [← pow_add]
    congr 1
    omega
  rw [hmul] at hv
  exact (Nat.div_lt_iff_lt_mul (by positivity)).2 (by simpa [mul_comm] using hv)

lemma cubeIndex_zero {l : ℕ} {m : ℕ} (x : Grid l m) :
    cubeIndex m 0 x = fun _ => 0 := by
  ext i
  unfold cubeIndex
  have hv : (x i).val < 2 ^ m := ZMod.val_lt _
  exact Nat.div_eq_of_lt (by simpa using hv)

lemma cubeIndex_self {l : ℕ} {m : ℕ} (x : Grid l m) :
    cubeIndex m m x = fun i => (x i).val := by
  ext i
  simp [cubeIndex]

lemma cubeIndex_parent {l : ℕ} {m k k' : ℕ} (hkk' : k ≤ k') (hk'm : k' ≤ m)
    (x : Grid l m) :
    parentIndex k k' (cubeIndex m k' x) = cubeIndex m k x := by
  ext i
  unfold parentIndex cubeIndex
  rw [Nat.div_div_eq_div_mul]
  have hexp : (m - k') + (k' - k) = m - k := by omega
  rw [← pow_add, hexp]

lemma cubeIndex_eq_parent_iff {l : ℕ} {m k k' : ℕ} (hkk' : k ≤ k') (hk'm : k' ≤ m)
    (x : Grid l m) (J : Fin l → ℕ) :
    cubeIndex m k' x = J → parentIndex k k' J = cubeIndex m k x := by
  rintro rfl
  exact cubeIndex_parent hkk' hk'm x

lemma mem_cubes_iff {l : ℕ} {m k : ℕ} {A : Finset (Grid l m)} {I : Fin l → ℕ} :
    I ∈ cubes m k A ↔ ∃ x ∈ A, cubeIndex m k x = I := by
  simp [cubes]

lemma cubes_mono {l : ℕ} {m k : ℕ} {A B : Finset (Grid l m)} (h : A ⊆ B) :
    cubes m k A ⊆ cubes m k B :=
  image_subset_image h

/-! ## Uniform branching trees -/

/-- `A` is `(L, S, (R_s))`-uniform: at every scale `sL`, all occupied parent cubes
have exactly `R_s` occupied children at scale `(s+1)L`.

Here the fine resolution is `m = S * L`. -/
def IsUniform {l : ℕ} (L S : ℕ) (R : ℕ → ℕ) (A : Finset (Grid l (S * L))) : Prop :=
  ∀ s < S, ∀ I ∈ cubes (S * L) (s * L) A,
    ((cubes (S * L) ((s + 1) * L) A).filter
        (fun J => parentIndex (s * L) ((s + 1) * L) J = I)).card = R s

lemma IsUniform.subset_cubes {l L S : ℕ} {R : ℕ → ℕ} {A B : Finset (Grid l (S * L))}
    (h : B ⊆ A) (huni : IsUniform L S R A) :
    ∀ s < S, ∀ I ∈ cubes (S * L) (s * L) B,
      ((cubes (S * L) ((s + 1) * L) A).filter
          (fun J => parentIndex (s * L) ((s + 1) * L) J = I)).card = R s := by
  intro s hs I hI
  have hIA : I ∈ cubes (S * L) (s * L) A := cubes_mono h hI
  exact huni s hs I hIA

/-! ## Recursive split at the first `L` levels

We also give a recursive version of uniformity, splitting at the top `L` binary digits.
This form is convenient for the backward pruning arguments. -/

/-- The top child cube index at level `L` of a point on the grid of level `(S+1)*L`. -/
def topCube {l : ℕ} (S L : ℕ) (x : Grid l ((S + 1) * L)) : Fin l → ℕ :=
  fun i => (x i).val / 2 ^ (S * L)

/-- The renormalized point in the chosen top child cube. -/
def restOf {l : ℕ} (S L : ℕ) (x : Grid l ((S + 1) * L)) : Grid l (S * L) :=
  fun i => (((x i).val % 2 ^ (S * L) : ℕ) : ZMod (2 ^ (S * L)))

lemma val_restOf {l : ℕ} (S L : ℕ) (x : Grid l ((S + 1) * L)) (i : Fin l) :
    ((restOf S L x i).val) = (x i).val % 2 ^ (S * L) := by
  unfold restOf
  apply ZMod.val_natCast_of_lt
  exact Nat.mod_lt _ (by positivity)

lemma topCube_eq_cubeIndex {l : ℕ} (S L : ℕ) (x : Grid l ((S + 1) * L)) :
    topCube S L x = cubeIndex ((S + 1) * L) L x := by
  ext i
  unfold topCube cubeIndex
  have hsub : (S + 1) * L - L = S * L := by
    rw [Nat.succ_mul]
    omega
  rw [hsub]

/-- The renormalized set of a top-level block. -/
def topBlock {l : ℕ} (S L : ℕ) (A : Finset (Grid l ((S + 1) * L)))
    (I : Fin l → ℕ) : Finset (Grid l (S * L)) :=
  (A.filter (fun x => topCube S L x = I)).image (restOf S L)

/-- Recursive uniformity. -/
def IsUniformRec {l : ℕ} (L : ℕ) : (S : ℕ) → (ℕ → ℕ) → Finset (Grid l (S * L)) → Prop
  | 0, _, _ => True
  | S + 1, R, A =>
      (A.Nonempty → (A.image (topCube S L)).card = R 0) ∧
      ∀ I ∈ A.image (topCube S L), IsUniformRec L S (fun s => R (s + 1)) (topBlock S L A I)

lemma topCube_val_inj {l : ℕ} (S L : ℕ) (x y : Grid l ((S + 1) * L)) :
    topCube S L x = topCube S L y → restOf S L x = restOf S L y → x = y := by
  intro h1 h2
  ext i
  have hvx : (x i).val = topCube S L x i * 2 ^ (S * L) + (restOf S L x i).val := by
    rw [val_restOf]
    have hq := Nat.div_add_mod (x i).val (2 ^ (S * L))
    rw [mul_comm]
    exact hq
  have hvy : (y i).val = topCube S L y i * 2 ^ (S * L) + (restOf S L y i).val := by
    rw [val_restOf]
    have hq := Nat.div_add_mod (y i).val (2 ^ (S * L))
    rw [mul_comm]
    exact hq
  have hcongr1 := congrFun h1 i
  have hcongr2 := congrFun h2 i
  have hval : (x i).val = (y i).val := by
    rw [hvx, hvy, hcongr1, hcongr2]
  exact (ZMod.val_injective (2 ^ (S + 1) * L) hval)

end Shmerkin2023
