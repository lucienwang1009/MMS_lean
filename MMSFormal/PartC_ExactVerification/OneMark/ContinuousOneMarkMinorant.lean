import MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkData
import MMSFormal.PartC_ExactVerification.Minorants.MomentEightMinorant

namespace MMSFormal.OneMark.Continuous
open TwoMark.Archive (value octicPass minorant_of_octicPass)

private theorem scale_octic (cs : List ℤ) (x : ℝ) :
    value (cs.map (fun c => 100*c)) x = 100*value cs x := by
  induction cs with
  | nil => simp [value]
  | cons c cs ih =>
    change ((100*c : ℤ):ℝ) + x * value (cs.map (fun d => 100*d)) x =
      100 * ((c:ℝ) + x * value cs x)
    rw [ih,Int.cast_mul]
    push_cast
    ring

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem signs : rows.all (fun r => [false,true].all
    (fun b => octicPass ((r.polys b).map (fun c => 100*c)))) = true := by decide +kernel

theorem indicator_bound (r : Row) (hr : r ∈ rows) (b : Bool) (x : ℝ) :
    value (r.polys b) x ≤ 10^10*(if 0 ≤ x then 1 else 0) := by
  have h := minorant_of_octicPass
    (List.all_eq_true.mp (List.all_eq_true.mp signs r hr) b (by cases b <;> simp)) x
  rw [scale_octic] at h
  linarith only [h]

theorem degree_of_mem (r : Row) (hr : r ∈ rows) (b : Bool) : (r.polys b).length ≤ 9 := by
  have h : rows.all (fun t => [false,true].all (fun j => decide ((t.polys j).length ≤ 9))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h r hr) b (by cases b <;> simp))

end MMSFormal.OneMark.Continuous
