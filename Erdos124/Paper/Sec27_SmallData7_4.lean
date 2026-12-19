import Erdos124.Paper.Sec27_SmallAux

/-!
# The covering of the tuples of size `7` with elements at most `20` (chunk `4`)

Every tuple `D ⊆ {3..20}` with `7` elements, `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` whose smallest
element lies in `{3..3}`, whose second element lies in `{8..15}` contains one of the bases of
`coverPairs7_4`, paired with the position of the corresponding certificate in `baseList`.
The check is a `decide`.

No `sorry`, `admit`, custom axiom or `native_decide` is used.
-/

namespace Erdos124.Paper.Small

open Erdos124
open Erdos124.Paper

/-- The bases that cover the tuples of size `7`, most useful first, with their index in
`baseList`. -/
def coverPairs7_4 : List (ℕ × ℕ) :=
  [ (2824, 399)
  , (4872, 400)
  , (3336, 388)
  , (8968, 401)
  , (5384, 389)
  , (18696, 398)
  , (19464, 6)
  , (9480, 390)
  , (17672, 391)
  , (35848, 7)
  , (13832, 1036)
  , (14856, 1065)
  , (68616, 8)
  , (34056, 392)
  , (14600, 915)
  , (28936, 945)
  , (22024, 1037)
  , (26120, 1045)
  , (23048, 1066)
  , (134152, 9)
  , (27144, 1074)
  , (49928, 995)
  , (39176, 916)
  , (43272, 924)
  , (38408, 1038)
  , (42504, 1046)
  , (45320, 946)
  , (39432, 1067)
  , (66824, 393)
  , (82696, 996)
  , (99080, 999)
  , (71944, 917)
  , (76040, 925)
  , (7688, 1027)
  , (71176, 1039)
  , (50696, 1051)
  , (29192, 1088)
  , (53512, 950)
  , (43528, 1075)
  , (1049864, 394)
  , (148232, 997)
  , (164616, 1000)
  , (197384, 1002)
  , (11784, 1028)
  , (75272, 1047)
  , (268552, 918)
  , (78088, 947)
  , (132872, 989)
  , (279304, 998)
  , (295688, 1001)
  , (328456, 1003)
  , (530696, 919)
  , (534792, 926)
  , (100616, 932)
  , (90376, 965)
  , (265736, 1030)
  , (136712, 1040)
  , (83464, 1052)
  , (72200, 1068)
  , (51720, 1079)
  ]

set_option maxRecDepth 400000 in
set_option maxHeartbeats 40000000 in
/-- Every tuple of size `7` in `{3..20}` with `gcd D = 1` and `σ(D) ≥ 1 + 1/1000` contains one
of the bases. -/
lemma small_ok7_4 : ∀ a ∈ (Finset.Icc 3 3 : Finset ℕ),
    ∀ b ∈ (Finset.Icc (a + 1) 20 : Finset ℕ),
    8 ≤ b → b ≤ 15 →
    ∀ c ∈ (Finset.Icc (b + 1) 20 : Finset ℕ),
    ∀ d ∈ (Finset.Icc (c + 1) 20 : Finset ℕ),
    ∀ e ∈ (Finset.Icc (d + 1) 20 : Finset ℕ),
    ∀ f ∈ (Finset.Icc (e + 1) 20 : Finset ℕ),
    ∀ g ∈ (Finset.Icc (f + 1) 20 : Finset ℕ),
    ({a, b, c, d, e, f, g} : Finset ℕ).gcd id = 1 → 1001 * L ≤ 1000 * sigI {a, b, c, d, e, f, g} →
    ∃ p ∈ coverPairs7_4, p.1 &&& mask {a, b, c, d, e, f, g} = p.1 := by decide

end Erdos124.Paper.Small
