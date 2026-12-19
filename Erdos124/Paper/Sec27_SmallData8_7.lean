import Erdos124.Paper.Sec27_SmallAux

/-!
# The covering of the tuples of size `8` with elements at most `20` (chunk `7`)

Every tuple `D ⊆ {3..20}` with `8` elements, `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` whose smallest
element lies in `{4..4}`, whose second element lies in `{5..5}`, whose third element lies in `{6..7}` contains one of the bases of
`coverPairs8_7`, paired with the position of the corresponding certificate in `baseList`.
The check is a `decide`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

namespace Erdos124.Paper.Small

open Erdos124
open Erdos124.Paper

/-- The bases that cover the tuples of size `8`, most useful first, with their index in
`baseList`. -/
def coverPairs8_7 : List (ℕ × ℕ) :=
  [ (240, 417)
  , (368, 418)
  , (432, 424)
  , (624, 419)
  , (688, 425)
  , (1136, 404)
  , (1200, 420)
  , (2160, 405)
  , (262320, 421)
  , (4208, 406)
  , (8304, 407)
  , (6320, 1150)
  , (10416, 1151)
  , (12464, 1158)
  , (16496, 408)
  , (18608, 1152)
  , (20656, 1159)
  , (24752, 1164)
  , (65648, 409)
  , (34992, 1153)
  , (37040, 1160)
  , (41136, 1165)
  , (49328, 1167)
  , (131184, 410)
  , (67760, 1154)
  , (528560, 1161)
  , (532656, 1166)
  , (540848, 1168)
  , (557232, 1170)
  ]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 40000000 in
/-- Every tuple of size `8` in `{3..20}` with `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` contains one
of the bases. -/
lemma small_ok8_7 : ∀ a ∈ (Finset.Icc 4 4 : Finset ℕ),
    ∀ b ∈ (Finset.Icc (a + 1) 20 : Finset ℕ),
    5 ≤ b → b ≤ 5 →
    ∀ c ∈ (Finset.Icc (b + 1) 20 : Finset ℕ),
    6 ≤ c → c ≤ 7 →
    ∀ d ∈ (Finset.Icc (c + 1) 20 : Finset ℕ),
    ∀ e ∈ (Finset.Icc (d + 1) 20 : Finset ℕ),
    ∀ f ∈ (Finset.Icc (e + 1) 20 : Finset ℕ),
    ∀ g ∈ (Finset.Icc (f + 1) 20 : Finset ℕ),
    ∀ h ∈ (Finset.Icc (g + 1) 20 : Finset ℕ),
    ({a, b, c, d, e, f, g, h} : Finset ℕ).gcd id = 1 → 1001 * L ≤ 1000 * sigI {a, b, c, d, e, f, g, h} →
    ∃ p ∈ coverPairs8_7, p.1 &&& mask {a, b, c, d, e, f, g, h} = p.1 := by decide

end Erdos124.Paper.Small
