import Erdos124.Paper.Sec27_SmallAux

/-!
# The covering of the tuples of size `6` with elements at most `30` (chunk `10`)

Every tuple `D ⊆ {3..30}` with `6` elements, `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` whose smallest
element lies in `{3..3}`, whose second element lies in `{6..6}`, whose third element lies in `{9..11}` contains one of the bases of
`coverPairsW6_10`, paired with the position of the corresponding certificate in `baseList`.
The check is a `decide`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

namespace Erdos124.Paper.Small

open Erdos124
open Erdos124.Paper

/-- The bases that cover the tuples of size `6`, most useful first, with their index in
`baseList`. -/
def coverPairsW6_10 : List (ℕ × ℕ) :=
  [ (3144, 279)
  , (16968, 346)
  , (5192, 280)
  , (66120, 347)
  , (131656, 348)
  , (10312, 286)
  , (17480, 281)
  , (33864, 282)
  , (34888, 288)
  , (18504, 287)
  , (263240, 285)
  , (12360, 290)
  , (6728, 680)
  , (528968, 691)
  , (532552, 296)
  , (264776, 681)
  , (1053256, 692)
  , (525896, 669)
  , (526920, 682)
  , (1050184, 670)
  , (1051208, 683)
  , (41544, 699)
  , (66632, 283)
  , (9800, 668)
  , (2098760, 671)
  , (2099784, 684)
  , (270920, 700)
  , (1056840, 297)
  , (4195912, 672)
  , (4196936, 685)
  , (4198984, 693)
  , (67656, 289)
  , (8390216, 673)
  , (8391240, 686)
  , (16778824, 674)
  , (16779848, 687)
  , (8393288, 694)
  , (132168, 284)
  , (8396872, 298)
  , (33556040, 675)
  , (33557064, 688)
  , (135240, 293)
  , (67110472, 676)
  , (33559112, 695)
  , (268437064, 677)
  , (67113544, 696)
  , (268440136, 697)
  , (536875592, 698)
  , (557640, 707)
  , (536872520, 678)
  , (67111496, 689)
  , (2105928, 701)
  , (268360, 552)
  , (1073743432, 679)
  , (1081928, 708)
  , (4227656, 709)
  ]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 40000000 in
/-- Every tuple of size `6` in `{3..30}` with `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` contains one
of the bases. -/
lemma small_okW6_10 : ∀ a ∈ (Finset.Icc 3 3 : Finset ℕ),
    ∀ b ∈ (Finset.Icc (a + 1) 30 : Finset ℕ),
    6 ≤ b → b ≤ 6 →
    ∀ c ∈ (Finset.Icc (b + 1) 30 : Finset ℕ),
    9 ≤ c → c ≤ 11 →
    ∀ d ∈ (Finset.Icc (c + 1) 30 : Finset ℕ),
    ∀ e ∈ (Finset.Icc (d + 1) 30 : Finset ℕ),
    ∀ f ∈ (Finset.Icc (e + 1) 30 : Finset ℕ),
    ({a, b, c, d, e, f} : Finset ℕ).gcd id = 1 → 1001 * L ≤ 1000 * sigI {a, b, c, d, e, f} →
    ∃ p ∈ coverPairsW6_10, p.1 &&& mask {a, b, c, d, e, f} = p.1 := by decide

end Erdos124.Paper.Small
