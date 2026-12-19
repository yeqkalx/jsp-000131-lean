import Erdos124.Paper.Sec27_SmallAux

/-!
# The covering of the tuples of size `8` with elements at most `20` (chunk `8`)

Every tuple `D ⊆ {3..20}` with `8` elements, `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` whose smallest
element lies in `{4..4}`, whose second element lies in `{5..5}`, whose third element lies in `{8..15}` contains one of the bases of
`coverPairs8_8`, paired with the position of the corresponding certificate in `baseList`.
The check is a `decide`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

namespace Erdos124.Paper.Small

open Erdos124
open Erdos124.Paper

/-- The bases that cover the tuples of size `8`, most useful first, with their index in
`baseList`. -/
def coverPairs8_8 : List (ℕ × ℕ) :=
  [ (1328, 426)
  , (2608, 427)
  , (4656, 428)
  , (5168, 402)
  , (8752, 429)
  , (9264, 403)
  , (6448, 1193)
  , (10544, 1194)
  , (12592, 1202)
  , (14384, 1122)
  , (17200, 1231)
  , (18736, 1195)
  , (20784, 1203)
  , (24880, 1209)
  , (17968, 1242)
  , (19504, 1114)
  , (22576, 1123)
  , (26672, 1125)
  , (28720, 1131)
  , (100400, 1126)
  , (33584, 1232)
  , (35120, 1196)
  , (37168, 1204)
  , (41264, 1210)
  , (49456, 1213)
  , (34352, 1243)
  , (49712, 1251)
  , (35888, 1115)
  , (50224, 1118)
  , (137264, 1124)
  , (167984, 1132)
  , (395312, 1127)
  , (66352, 1233)
  , (67888, 1197)
  , (69936, 1205)
  , (74032, 1211)
  , (82224, 1214)
  , (164144, 1216)
  , (67120, 1244)
  , (82480, 1252)
  , (98864, 1253)
  , (68656, 1116)
  , (82992, 1119)
  , (1180720, 1120)
  , (788528, 1129)
  , (657456, 1128)
  , (299056, 1133)
  , (655664, 1220)
  , (655920, 1255)
  , (204848, 1135)
  , (131888, 1234)
  , (133424, 1198)
  , (135472, 1206)
  , (139568, 1212)
  , (295216, 1217)
  , (132656, 1245)
  , (164400, 1254)
  , (230448, 1447)
  , (602160, 1448)
  ]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 40000000 in
/-- Every tuple of size `8` in `{3..20}` with `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` contains one
of the bases. -/
lemma small_ok8_8 : ∀ a ∈ (Finset.Icc 4 4 : Finset ℕ),
    ∀ b ∈ (Finset.Icc (a + 1) 20 : Finset ℕ),
    5 ≤ b → b ≤ 5 →
    ∀ c ∈ (Finset.Icc (b + 1) 20 : Finset ℕ),
    8 ≤ c → c ≤ 15 →
    ∀ d ∈ (Finset.Icc (c + 1) 20 : Finset ℕ),
    ∀ e ∈ (Finset.Icc (d + 1) 20 : Finset ℕ),
    ∀ f ∈ (Finset.Icc (e + 1) 20 : Finset ℕ),
    ∀ g ∈ (Finset.Icc (f + 1) 20 : Finset ℕ),
    ∀ h ∈ (Finset.Icc (g + 1) 20 : Finset ℕ),
    ({a, b, c, d, e, f, g, h} : Finset ℕ).gcd id = 1 → 1001 * L ≤ 1000 * sigI {a, b, c, d, e, f, g, h} →
    ∃ p ∈ coverPairs8_8, p.1 &&& mask {a, b, c, d, e, f, g, h} = p.1 := by decide

end Erdos124.Paper.Small
