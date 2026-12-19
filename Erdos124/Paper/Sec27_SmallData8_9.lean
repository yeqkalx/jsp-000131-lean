import Erdos124.Paper.Sec27_SmallAux

/-!
# The covering of the tuples of size `8` with elements at most `20` (chunk `9`)

Every tuple `D ⊆ {3..20}` with `8` elements, `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` whose smallest
element lies in `{4..4}`, whose second element lies in `{6..6}` contains one of the bases of
`coverPairs8_9`, paired with the position of the corresponding certificate in `baseList`.
The check is a `decide`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

namespace Erdos124.Paper.Small

open Erdos124
open Erdos124.Paper

/-- The bases that cover the tuples of size `8`, most useful first, with their index in
`baseList`. -/
def coverPairs8_9 : List (ℕ × ℕ) :=
  [ (464, 433)
  , (720, 434)
  , (2384, 435)
  , (2256, 430)
  , (2640, 436)
  , (4304, 431)
  , (1872, 1304)
  , (262352, 432)
  , (4944, 1306)
  , (9552, 1288)
  , (5712, 1313)
  , (7248, 1257)
  , (37200, 1296)
  , (9040, 1307)
  , (132432, 1289)
  , (9808, 1314)
  , (11344, 1258)
  , (37456, 1318)
  , (270672, 1298)
  , (25168, 1319)
  , (9424, 1269)
  , (17232, 1308)
  , (525648, 1290)
  , (18000, 1315)
  , (37968, 1260)
  , (135504, 1297)
  , (77904, 1264)
  , (49488, 1300)
  , (1057104, 1299)
  , (17616, 1270)
  , (24784, 1279)
  , (33616, 1309)
  , (34384, 1316)
  , (68688, 1259)
  , (51280, 1263)
  , (393808, 1321)
  , (541008, 1301)
  , (86544, 1338)
  , (34000, 1271)
  , (41168, 1280)
  , (49360, 1282)
  , (66384, 1310)
  , (67152, 1317)
  , (536656, 1266)
  , (296016, 1262)
  , (274512, 1265)
  , (196816, 1283)
  , (98640, 1302)
  , (155728, 1268)
  , (66768, 1272)
  , (532688, 1281)
  , (131920, 1311)
  ]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 40000000 in
/-- Every tuple of size `8` in `{3..20}` with `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` contains one
of the bases. -/
lemma small_ok8_9 : ∀ a ∈ (Finset.Icc 4 4 : Finset ℕ),
    ∀ b ∈ (Finset.Icc (a + 1) 20 : Finset ℕ),
    6 ≤ b → b ≤ 6 →
    ∀ c ∈ (Finset.Icc (b + 1) 20 : Finset ℕ),
    ∀ d ∈ (Finset.Icc (c + 1) 20 : Finset ℕ),
    ∀ e ∈ (Finset.Icc (d + 1) 20 : Finset ℕ),
    ∀ f ∈ (Finset.Icc (e + 1) 20 : Finset ℕ),
    ∀ g ∈ (Finset.Icc (f + 1) 20 : Finset ℕ),
    ∀ h ∈ (Finset.Icc (g + 1) 20 : Finset ℕ),
    ({a, b, c, d, e, f, g, h} : Finset ℕ).gcd id = 1 → 1001 * L ≤ 1000 * sigI {a, b, c, d, e, f, g, h} →
    ∃ p ∈ coverPairs8_9, p.1 &&& mask {a, b, c, d, e, f, g, h} = p.1 := by decide

end Erdos124.Paper.Small
