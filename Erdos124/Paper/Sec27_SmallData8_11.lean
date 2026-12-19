import Erdos124.Paper.Sec27_SmallAux

/-!
# The covering of the tuples of size `8` with elements at most `20` (chunk `11`)

Every tuple `D ⊆ {3..20}` with `8` elements, `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` whose smallest
element lies in `{5..5}`, whose second element lies in `{6..6}` contains one of the bases of
`coverPairs8_11`, paired with the position of the corresponding certificate in `baseList`.
The check is a `decide`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

namespace Erdos124.Paper.Small

open Erdos124
open Erdos124.Paper

/-- The bases that cover the tuples of size `8`, most useful first, with their index in
`baseList`. -/
def coverPairs8_11 : List (ℕ × ℕ) :=
  [ (480, 440)
  , (736, 441)
  , (1888, 1351)
  , (3296, 1340)
  , (2912, 1352)
  , (3424, 1347)
  , (5344, 1341)
  , (4960, 1353)
  , (6368, 1342)
  , (3680, 1354)
  , (41184, 1343)
  , (5472, 1348)
  , (24928, 1349)
  , (82144, 1344)
  , (25696, 1339)
  , (41312, 1350)
  ]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 40000000 in
/-- Every tuple of size `8` in `{3..20}` with `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` contains one
of the bases. -/
lemma small_ok8_11 : ∀ a ∈ (Finset.Icc 5 5 : Finset ℕ),
    ∀ b ∈ (Finset.Icc (a + 1) 20 : Finset ℕ),
    6 ≤ b → b ≤ 6 →
    ∀ c ∈ (Finset.Icc (b + 1) 20 : Finset ℕ),
    ∀ d ∈ (Finset.Icc (c + 1) 20 : Finset ℕ),
    ∀ e ∈ (Finset.Icc (d + 1) 20 : Finset ℕ),
    ∀ f ∈ (Finset.Icc (e + 1) 20 : Finset ℕ),
    ∀ g ∈ (Finset.Icc (f + 1) 20 : Finset ℕ),
    ∀ h ∈ (Finset.Icc (g + 1) 20 : Finset ℕ),
    ({a, b, c, d, e, f, g, h} : Finset ℕ).gcd id = 1 → 1001 * L ≤ 1000 * sigI {a, b, c, d, e, f, g, h} →
    ∃ p ∈ coverPairs8_11, p.1 &&& mask {a, b, c, d, e, f, g, h} = p.1 := by decide

end Erdos124.Paper.Small
