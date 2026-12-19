import Erdos124.Paper.Sec27_SmallAux

/-!
# The covering of the tuples of size `8` with elements at most `20` (chunk `2`)

Every tuple `D ⊆ {3..20}` with `8` elements, `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` whose smallest
element lies in `{3..3}`, whose second element lies in `{4..4}`, whose third element lies in `{8..15}` contains one of the bases of
`coverPairs8_2`, paired with the position of the corresponding certificate in `baseList`.
The check is a `decide`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

namespace Erdos124.Paper.Small

open Erdos124
open Erdos124.Paper

/-- The bases that cover the tuples of size `8`, most useful first, with their index in
`baseList`. -/
def coverPairs8_2 : List (ℕ × ℕ) :=
  [ (280, 4)
  , (2072, 0)
  , (1560, 126)
  , (4632, 128)
  , (5144, 10)
  , (8728, 129)
  , (9240, 11)
  , (12312, 28)
  , (16920, 130)
  , (17432, 12)
  , (20504, 29)
  , (40984, 40)
  , (33304, 131)
  , (33816, 13)
  , (36888, 30)
  , (73752, 41)
  , (49176, 50)
  , (66072, 132)
  , (66584, 14)
  , (528408, 31)
  , (139288, 42)
  , (540696, 51)
  , (98328, 60)
  ]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 40000000 in
/-- Every tuple of size `8` in `{3..20}` with `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` contains one
of the bases. -/
lemma small_ok8_2 : ∀ a ∈ (Finset.Icc 3 3 : Finset ℕ),
    ∀ b ∈ (Finset.Icc (a + 1) 20 : Finset ℕ),
    4 ≤ b → b ≤ 4 →
    ∀ c ∈ (Finset.Icc (b + 1) 20 : Finset ℕ),
    8 ≤ c → c ≤ 15 →
    ∀ d ∈ (Finset.Icc (c + 1) 20 : Finset ℕ),
    ∀ e ∈ (Finset.Icc (d + 1) 20 : Finset ℕ),
    ∀ f ∈ (Finset.Icc (e + 1) 20 : Finset ℕ),
    ∀ g ∈ (Finset.Icc (f + 1) 20 : Finset ℕ),
    ∀ h ∈ (Finset.Icc (g + 1) 20 : Finset ℕ),
    ({a, b, c, d, e, f, g, h} : Finset ℕ).gcd id = 1 → 1001 * L ≤ 1000 * sigI {a, b, c, d, e, f, g, h} →
    ∃ p ∈ coverPairs8_2, p.1 &&& mask {a, b, c, d, e, f, g, h} = p.1 := by decide

end Erdos124.Paper.Small
