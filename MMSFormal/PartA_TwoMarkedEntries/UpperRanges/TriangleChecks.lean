import MMSFormal.PartA_TwoMarkedEntries.LowerRectangles.SecondSigns
import Mathlib.Tactic.FinCases

namespace MMSFormal.Edition24.TwoUpper
open TwoMark (Box)
open Second

/-- The narrow M≥D triangle in the high-D row uses D=M−δ with δ∈[0,1/20]. -/
def triangle : Box := ⟨1/5,2/9,0,1/32,31/20,8/5,0,1/20⟩

def triangleTest : Fin 7 → Check :=
  ![.fourthLow 0 (7/2), .fourthHigh 0 (7/2), .standardized 0 ((1/20)^2) true,
    .fourthLow 1 4, .fourthHigh 1 4, .standardized 1 9 false, .score (23/200) (19/20) (some 0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem triangle_checked (i : Fin 7) : Checked triangle false true (triangleTest i) = true := by
  fin_cases i <;> decide +kernel

/-- The complementary high-D region has a nonnegative shift in the block
omitting both marks. The n−2 induction gives at least one fifth in that block. -/
def upperBox : Box := ⟨1/5,2/9,0,1/32,11/10,8/5,3/2,19/10⟩

def upperTest : Fin 2 → Check :=
  ![.standardized 1 2 false, .score (1/5) (2/3) (some 0)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem upper_checked (i : Fin 2) : Checked upperBox false false (upperTest i) = true := by
  fin_cases i <;> decide +kernel

end MMSFormal.Edition24.TwoUpper
