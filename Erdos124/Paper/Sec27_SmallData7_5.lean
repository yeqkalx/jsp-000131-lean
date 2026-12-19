import Erdos124.Paper.Sec27_SmallAux

/-!
# The covering of the tuples of size `7` with elements at most `20` (chunk `5`)

Every tuple `D ⊆ {3..20}` with `7` elements, `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` whose smallest
element lies in `{4..4}`, whose second element lies in `{5..5}` contains one of the bases of
`coverPairs7_5`, paired with the position of the corresponding certificate in `baseList`.
The check is a `decide`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

namespace Erdos124.Paper.Small

open Erdos124
open Erdos124.Paper

/-- The bases that cover the tuples of size `7`, most useful first, with their index in
`baseList`. -/
def coverPairs7_5 : List (ℕ × ℕ) :=
  [ (240, 417)
  , (368, 418)
  , (432, 424)
  , (624, 419)
  , (688, 425)
  , (1328, 426)
  , (2608, 427)
  , (1136, 404)
  , (1200, 420)
  , (2160, 405)
  , (4656, 428)
  , (262320, 421)
  , (4208, 406)
  , (8752, 429)
  , (8304, 407)
  , (5168, 402)
  , (6448, 1193)
  , (6320, 1150)
  , (10544, 1194)
  , (12592, 1202)
  , (16496, 408)
  , (10416, 1151)
  , (12464, 1158)
  , (17200, 1231)
  , (18736, 1195)
  , (20784, 1203)
  , (17968, 1242)
  , (9264, 403)
  , (24880, 1209)
  , (65648, 409)
  , (18608, 1152)
  , (20656, 1159)
  , (24752, 1164)
  , (33584, 1232)
  , (35120, 1196)
  , (34352, 1243)
  , (37168, 1204)
  , (34992, 1153)
  , (37040, 1160)
  , (41136, 1165)
  , (49328, 1167)
  , (66352, 1233)
  , (67888, 1197)
  , (131184, 410)
  , (196784, 1171)
  , (41264, 1210)
  , (67760, 1154)
  , (528560, 1161)
  , (532656, 1166)
  , (131888, 1234)
  , (67120, 1244)
  , (19504, 1114)
  , (540848, 1168)
  , (69936, 1205)
  , (14384, 1122)
  , (262256, 411)
  , (133296, 1155)
  , (557232, 1170)
  , (262960, 1235)
  , (133424, 1198)
  , (49456, 1213)
  ]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 40000000 in
/-- Every tuple of size `7` in `{3..20}` with `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` contains one
of the bases. -/
lemma small_ok7_5 : ∀ a ∈ (Finset.Icc 4 4 : Finset ℕ),
    ∀ b ∈ (Finset.Icc (a + 1) 20 : Finset ℕ),
    5 ≤ b → b ≤ 5 →
    ∀ c ∈ (Finset.Icc (b + 1) 20 : Finset ℕ),
    ∀ d ∈ (Finset.Icc (c + 1) 20 : Finset ℕ),
    ∀ e ∈ (Finset.Icc (d + 1) 20 : Finset ℕ),
    ∀ f ∈ (Finset.Icc (e + 1) 20 : Finset ℕ),
    ∀ g ∈ (Finset.Icc (f + 1) 20 : Finset ℕ),
    ({a, b, c, d, e, f, g} : Finset ℕ).gcd id = 1 → 1001 * L ≤ 1000 * sigI {a, b, c, d, e, f, g} →
    ∃ p ∈ coverPairs7_5, p.1 &&& mask {a, b, c, d, e, f, g} = p.1 := by decide

end Erdos124.Paper.Small
