import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedPacked
import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedDomain

namespace MMSFormal.MomentTwelve.Fixed
open Finset Archive Bernstein

private theorem point_control (i : Fin 13) (d : ℕ) :
    powerControl 12 0 0 i d = if d=0 then 1 else 0 := by
  cases d with
  | zero => simp [powerControl]
  | succ d =>
    simp only [powerControl,Nat.succ_ne_zero,if_false]
    apply sum_eq_zero
    intro j hj
    cases j <;> simp

/-- When the mark interval is the single point zero, all thirteen
degree-elevated head ordinates have exactly the same weights. -/
private theorem head_zero (r : FixedRow) (h : r.mark=none) (i : Fin 13) :
    headRow r i = headRow r 0 := by
  simp [headRow,headLo,headHi,h,point_control]

def zeroPass (r : FixedRow) : Bool :=
  testBox (fun _ => r.lo) (fun _ => r.hi) (headRow r 0)

theorem zeroPass_sound (r : FixedRow) (hr : r∈fixedRows) (h : r.mark=none)
    (pass : zeroPass r = true) : ScoreBound r := by
  have ps := parameters r hr
  apply head_nonneg_score r (bounded r ps.2.2.2.1 ps.2.2.2.2)
  intro i z hz
  rw [head_zero r h i]
  exact testBox_sound _ _ _ pass z hz

end MMSFormal.MomentTwelve.Fixed
