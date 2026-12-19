import Erdos124.Paper.Sec27_SmallAux

/-!
# The covering of the tuples of size `6` with elements at most `30` (chunk `12`)

Every tuple `D ⊆ {3..30}` with `6` elements, `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` whose smallest
element lies in `{3..3}`, whose second element lies in `{7..7}`, whose third element lies in `{8..9}` contains one of the bases of
`coverPairsW6_12`, paired with the position of the corresponding certificate in `baseList`.
The check is a `decide`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

namespace Erdos124.Paper.Small

open Erdos124
open Erdos124.Paper

/-- The bases that cover the tuples of size `6`, most useful first, with their index in
`baseList`. -/
def coverPairsW6_12 : List (ℕ × ℕ) :=
  [ (904, 386)
  , (1416, 372)
  , (2440, 373)
  , (4488, 374)
  , (8584, 375)
  , (1049224, 387)
  , (3208, 349)
  , (5256, 350)
  , (6280, 358)
  , (9352, 351)
  , (10376, 359)
  , (17544, 352)
  , (18568, 360)
  , (33928, 353)
  , (12936, 857)
  , (66696, 354)
  , (132232, 355)
  , (65928, 376)
  , (67720, 361)
  , (21128, 858)
  , (263816, 840)
  , (131464, 377)
  , (133256, 362)
  , (25224, 867)
  , (35464, 849)
  , (37512, 859)
  , (540808, 368)
  , (525960, 841)
  , (70280, 860)
  , (41608, 868)
  , (2098312, 357)
  , (264328, 363)
  , (2130056, 371)
  , (8392840, 367)
  , (557192, 369)
  , (49800, 876)
  , (262536, 378)
  , (1048968, 379)
  , (2097544, 380)
  , (4194696, 381)
  , (8389000, 382)
  , (49544, 829)
  , (526472, 364)
  , (4196488, 365)
  , (8390792, 366)
  , (135816, 861)
  , (74376, 869)
  ]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 40000000 in
/-- Every tuple of size `6` in `{3..30}` with `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` contains one
of the bases. -/
lemma small_okW6_12 : ∀ a ∈ (Finset.Icc 3 3 : Finset ℕ),
    ∀ b ∈ (Finset.Icc (a + 1) 30 : Finset ℕ),
    7 ≤ b → b ≤ 7 →
    ∀ c ∈ (Finset.Icc (b + 1) 30 : Finset ℕ),
    8 ≤ c → c ≤ 9 →
    ∀ d ∈ (Finset.Icc (c + 1) 30 : Finset ℕ),
    ∀ e ∈ (Finset.Icc (d + 1) 30 : Finset ℕ),
    ∀ f ∈ (Finset.Icc (e + 1) 30 : Finset ℕ),
    ({a, b, c, d, e, f} : Finset ℕ).gcd id = 1 → 1001 * L ≤ 1000 * sigI {a, b, c, d, e, f} →
    ∃ p ∈ coverPairsW6_12, p.1 &&& mask {a, b, c, d, e, f} = p.1 := by decide

end Erdos124.Paper.Small
