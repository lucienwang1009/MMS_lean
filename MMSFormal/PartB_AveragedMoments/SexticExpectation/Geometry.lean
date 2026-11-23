import MMSFormal.PartB_AveragedMoments.SexticExpectation.Omission

namespace MMSFormal.Edition24.Sextic
open MMS.Sampling OneMark

/-- Both endpoint inequalities suffice for any concave quadratic on the closed interval. -/
private theorem concave_interval {A B C l r x : ℝ} (hA : 0 ≤ A) (hl : l ≤ x) (hr : x ≤ r)
    (lo : 0 ≤ C+B*l-A*l^2) (hi : 0 ≤ C+B*r-A*r^2) : 0 ≤ C+B*x-A*x^2 := by
  rcases (hl.trans hr).eq_or_lt with he | lt
  · have : x = l := by linarith
    rwa [this]
  apply nonneg_of_mul_nonneg_right (a := r-l) _ (sub_pos.mpr lt)
  nlinarith only [mul_nonneg lo (sub_nonneg.mpr hr),mul_nonneg hi (sub_nonneg.mpr hl),
    mul_nonneg (mul_nonneg (mul_nonneg hA (sub_nonneg.mpr hl)) (sub_nonneg.mpr hr)) (sub_nonneg.mpr lt.le)]

/-- Clear square roots in the bounds for the shift and the support cap.
The variance along the rectangle is V-R*D². -/
theorem scale_bounds {M D cap lo hi a t V R w U σ : ℝ}
    (hM : M ≤ cap) (dl : lo ≤ D) (dh : D ≤ hi) (d0 : 0 ≤ lo)
    (ha : 0 ≤ a) (hR : 0 ≤ R) (hw : 0 ≤ w) (hU : 0 ≤ U) (hs : 0 < σ)
    (var : σ^2 = V-R*D^2)
    (shift : w^2*(V-R*lo^2) ≤ (a*lo)^2)
    (left : (cap-t*lo)^2 ≤ U^2*(V-R*lo^2)) (right : (cap-t*hi)^2 ≤ U^2*(V-R*hi^2)) :
    w*σ ≤ a*D ∧ M-t*D ≤ U*σ := by
  have hD := d0.trans dl
  have mono : lo^2 ≤ D^2 := sq_le_sq' (by linarith) dl
  have wSq : (w*σ)^2 ≤ (a*D)^2 := by
    nlinarith only [congrArg (w^2*·) var,shift,
      mul_le_mul_of_nonneg_left mono (mul_nonneg (sq_nonneg w) hR),
      mul_le_mul_of_nonneg_left mono (sq_nonneg a)]
  have A0 : 0 ≤ U^2*R+t^2 := by positivity
  have bounds := concave_interval (A := U^2*R+t^2) (B := 2*cap*t)
    (C := U^2*V-cap^2) A0 dl dh (by nlinarith only [left]) (by nlinarith only [right])
  have hiSq : (cap-t*D)^2 ≤ (U*σ)^2 := by nlinarith only [bounds,congrArg (U^2*·) var]
  constructor
  · nlinarith only [wSq,mul_nonneg ha hD, mul_nonneg hw hs.le,
      sq_nonneg (w*σ-a*D)]
  · exact (sub_le_sub_right hM _).trans ((abs_le_of_sq_le_sq' hiSq (mul_nonneg hU hs.le)).2)
end MMSFormal.Edition24.Sextic
