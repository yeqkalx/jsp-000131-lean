import Erdos124.Paper.Sec27_SmallAux

/-!
# The covering of the tuples of size `7` with elements at most `20` (chunk `6`)

Every tuple `D ⊆ {3..20}` with `7` elements, `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` whose smallest
element lies in `{4..4}`, whose second element lies in `{6..7}` contains one of the bases of
`coverPairs7_6`, paired with the position of the corresponding certificate in `baseList`.
The check is a `decide`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

namespace Erdos124.Paper.Small

open Erdos124
open Erdos124.Paper

/-- The bases that cover the tuples of size `7`, most useful first, with their index in
`baseList`. -/
def coverPairs7_6 : List (ℕ × ℕ) :=
  [ (464, 433)
  , (720, 434)
  , (2384, 435)
  , (2256, 430)
  , (912, 438)
  , (4304, 431)
  , (1872, 1304)
  , (4944, 1306)
  , (2640, 436)
  , (9040, 1307)
  , (9424, 1269)
  , (9552, 1288)
  , (262352, 432)
  , (1424, 437)
  , (17616, 1270)
  , (17232, 1308)
  , (5712, 1313)
  , (37200, 1296)
  , (34000, 1271)
  , (132432, 1289)
  , (525648, 1290)
  , (2704, 439)
  , (33616, 1309)
  , (49488, 1300)
  , (9808, 1314)
  ]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 40000000 in
/-- Every tuple of size `7` in `{3..20}` with `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` contains one
of the bases. -/
lemma small_ok7_6 : ∀ a ∈ (Finset.Icc 4 4 : Finset ℕ),
    ∀ b ∈ (Finset.Icc (a + 1) 20 : Finset ℕ),
    6 ≤ b → b ≤ 7 →
    ∀ c ∈ (Finset.Icc (b + 1) 20 : Finset ℕ),
    ∀ d ∈ (Finset.Icc (c + 1) 20 : Finset ℕ),
    ∀ e ∈ (Finset.Icc (d + 1) 20 : Finset ℕ),
    ∀ f ∈ (Finset.Icc (e + 1) 20 : Finset ℕ),
    ∀ g ∈ (Finset.Icc (f + 1) 20 : Finset ℕ),
    ({a, b, c, d, e, f, g} : Finset ℕ).gcd id = 1 → 1001 * L ≤ 1000 * sigI {a, b, c, d, e, f, g} →
    ∃ p ∈ coverPairs7_6, p.1 &&& mask {a, b, c, d, e, f, g} = p.1 := by decide

end Erdos124.Paper.Small
