import Erdos124.Paper.Sec27_SmallAux

/-!
# The covering of the tuples of size `6` with elements at most `30` (chunk `6`)

Every tuple `D ⊆ {3..30}` with `6` elements, `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` whose smallest
element lies in `{3..3}`, whose second element lies in `{5..5}`, whose third element lies in `{8..9}` contains one of the bases of
`coverPairsW6_6`, paired with the position of the corresponding certificate in `baseList`.
The check is a `decide`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

namespace Erdos124.Paper.Small

open Erdos124
open Erdos124.Paper

/-- The bases that cover the tuples of size `6`, most useful first, with their index in
`baseList`. -/
def coverPairsW6_6 : List (ℕ × ℕ) :=
  [ (808, 266)
  , (1320, 247)
  , (1576, 267)
  , (2344, 248)
  , (2600, 268)
  , (4392, 249)
  , (4648, 269)
  , (8488, 250)
  , (16936, 270)
  , (16680, 251)
  , (33320, 271)
  , (33064, 252)
  , (66088, 272)
  , (65832, 253)
  , (131624, 273)
  , (131368, 254)
  , (262696, 274)
  , (262440, 255)
  , (1049128, 275)
  , (524584, 256)
  , (2097704, 276)
  , (2097448, 257)
  , (4194600, 258)
  , (4194856, 277)
  , (8388904, 259)
  , (16777512, 260)
  , (67109416, 278)
  , (67109160, 261)
  , (134218024, 262)
  , (532520, 183)
  , (8396840, 187)
  , (8912936, 212)
  , (268435752, 263)
  , (268443688, 188)
  , (17301544, 213)
  , (16785960, 521)
  , (134742056, 214)
  , (536871208, 264)
  , (134226472, 522)
  , (268959784, 215)
  , (536879656, 523)
  , (25166376, 525)
  , (1073742120, 265)
  , (1107305000, 1364)
  , (537395752, 524)
  , (1074266152, 216)
  ]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 40000000 in
/-- Every tuple of size `6` in `{3..30}` with `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` contains one
of the bases. -/
lemma small_okW6_6 : ∀ a ∈ (Finset.Icc 3 3 : Finset ℕ),
    ∀ b ∈ (Finset.Icc (a + 1) 30 : Finset ℕ),
    5 ≤ b → b ≤ 5 →
    ∀ c ∈ (Finset.Icc (b + 1) 30 : Finset ℕ),
    8 ≤ c → c ≤ 9 →
    ∀ d ∈ (Finset.Icc (c + 1) 30 : Finset ℕ),
    ∀ e ∈ (Finset.Icc (d + 1) 30 : Finset ℕ),
    ∀ f ∈ (Finset.Icc (e + 1) 30 : Finset ℕ),
    ({a, b, c, d, e, f} : Finset ℕ).gcd id = 1 → 1001 * L ≤ 1000 * sigI {a, b, c, d, e, f} →
    ∃ p ∈ coverPairsW6_6, p.1 &&& mask {a, b, c, d, e, f} = p.1 := by decide

end Erdos124.Paper.Small
