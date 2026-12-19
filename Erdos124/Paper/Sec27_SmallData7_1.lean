import Erdos124.Paper.Sec27_SmallAux

/-!
# The covering of the tuples of size `7` with elements at most `20` (chunk `1`)

Every tuple `D ⊆ {3..20}` with `7` elements, `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` whose smallest
element lies in `{3..3}`, whose second element lies in `{4..4}`, whose third element lies in `{10..16}` contains one of the bases of
`coverPairs7_1`, paired with the position of the corresponding certificate in `baseList`.
The check is a `decide`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

namespace Erdos124.Paper.Small

open Erdos124
open Erdos124.Paper

/-- The bases that cover the tuples of size `7`, most useful first, with their index in
`baseList`. -/
def coverPairs7_1 : List (ℕ × ℕ) :=
  [ (2072, 0)
  , (5144, 10)
  , (9240, 11)
  , (12312, 28)
  , (17432, 12)
  , (20504, 29)
  , (40984, 40)
  , (33816, 13)
  , (36888, 30)
  , (73752, 41)
  , (49176, 50)
  , (66584, 14)
  , (528408, 31)
  , (139288, 42)
  , (540696, 51)
  , (98328, 60)
  , (196632, 69)
  , (132120, 15)
  , (270360, 43)
  , (163864, 61)
  ]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 40000000 in
/-- Every tuple of size `7` in `{3..20}` with `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` contains one
of the bases. -/
lemma small_ok7_1 : ∀ a ∈ (Finset.Icc 3 3 : Finset ℕ),
    ∀ b ∈ (Finset.Icc (a + 1) 20 : Finset ℕ),
    4 ≤ b → b ≤ 4 →
    ∀ c ∈ (Finset.Icc (b + 1) 20 : Finset ℕ),
    10 ≤ c → c ≤ 16 →
    ∀ d ∈ (Finset.Icc (c + 1) 20 : Finset ℕ),
    ∀ e ∈ (Finset.Icc (d + 1) 20 : Finset ℕ),
    ∀ f ∈ (Finset.Icc (e + 1) 20 : Finset ℕ),
    ∀ g ∈ (Finset.Icc (f + 1) 20 : Finset ℕ),
    ({a, b, c, d, e, f, g} : Finset ℕ).gcd id = 1 → 1001 * L ≤ 1000 * sigI {a, b, c, d, e, f, g} →
    ∃ p ∈ coverPairs7_1, p.1 &&& mask {a, b, c, d, e, f, g} = p.1 := by decide

end Erdos124.Paper.Small
