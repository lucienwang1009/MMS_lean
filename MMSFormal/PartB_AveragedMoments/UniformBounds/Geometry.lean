import MMSFormal.PartB_AveragedMoments.SexticExpectation.Omission

namespace MMSFormal.Edition24.Sextic.Uniform
open MMS.Sampling OneMark

/-- Uniform endpoint propagation for the standardized omission branch.
The correction factor C is the quotient of residual and original sampling variances. -/
theorem std_bounds {l u p t T d e D M a w U σ C : ℝ}
    (pl : 0 ≤ l) (lp : l ≤ p) (pu : p ≤ u) (up : u ≤ 1/4) (h0 : 0 ≤ t) (ht : t ≤ T)
    (dl : 0 ≤ d) (de : d ≤ D) (dh : D ≤ e) (hm : M ≤ a) (hU : 0 ≤ U)
    (hs : 0 < σ) (hc : 1 ≤ C) (hc' : C ≤ (1+t)^2)
    (var : σ^2 = C*(1-p*(1-p)*(1+t)^2*D^2))
    (low : w^2*(1-l*(1-l)*d^2) ≤ (l*d)^2)
    (high : a^2 ≤ U^2*(1-u*(1-u)*(1+T)^2*e^2)) :
    w*σ ≤ p*(1+t)*D ∧ M-D*t ≤ U*σ := by
  have p0 := pl.trans lp
  have D0 := dl.trans de
  have dmono : d^2 ≤ D^2 := (sq_le_sq₀ dl D0).mpr de
  have emono : D^2 ≤ e^2 := (sq_le_sq₀ D0 (D0.trans dh)).mpr dh
  have pm : l*(1-l) ≤ p*(1-p) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr lp) (show 0 ≤ 1-l-p by linarith)]
  have um : p*(1-p) ≤ u*(1-u) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr pu) (show 0 ≤ 1-p-u by linarith)]
  have vs : 0 ≤ p*(1-p) := mul_nonneg p0 (by linarith)
  have vl : 0 ≤ l*(1-l) := mul_nonneg pl (by linarith)
  have vU : 0 ≤ u*(1-u) := vs.trans um
  have one : 0 ≤ 1+t := by linarith
  have tm : (1:ℝ) ≤ (1+t)^2 := by nlinarith only [h0,sq_nonneg t]
  have tm' : (1+t)^2 ≤ (1+T)^2 := (sq_le_sq₀ one (by linarith)).mpr (by linarith)
  let W := 1-p*(1-p)*(1+t)^2*D^2
  have W0 : 0 ≤ W := nonneg_of_mul_nonneg_right (by change 0 ≤ C*_; rw [←var]; positivity) (by linarith : 0 < C)
  have cmpL : l*(1-l)*d^2 ≤ p*(1-p)*(1+t)^2*D^2 := by
    exact (mul_le_mul pm dmono (sq_nonneg d) vs).trans
      (mul_le_mul_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left tm vs) (sq_nonneg D))
  have cmpU := mul_le_mul (mul_le_mul um tm' (sq_nonneg _) vU) emono (sq_nonneg D)
    (mul_nonneg vU (sq_nonneg _))
  have Wl : W ≤ 1-l*(1-l)*d^2 := by dsimp [W]; linarith only [cmpL]
  have Wu : 1-u*(1-u)*(1+T)^2*e^2 ≤ W := by dsimp [W]; linarith only [cmpU]
  have vlow : σ^2 ≤ (1+t)^2*(1-l*(1-l)*d^2) :=
    var.trans_le (mul_le_mul hc' Wl W0 (sq_nonneg _))
  have vhi : 1-u*(1-u)*(1+T)^2*e^2 ≤ σ^2 := by
    rw [var]
    exact Wu.trans (by simpa using mul_le_mul_of_nonneg_right hc W0)
  have ld := mul_le_mul lp de dl p0
  have ld' := (sq_le_sq₀ (mul_nonneg pl dl) (mul_nonneg p0 D0)).mpr ld
  have sq1 : (w*σ)^2 ≤ (p*(1+t)*D)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left vlow (sq_nonneg w),mul_le_mul_of_nonneg_left low (sq_nonneg (1+t)),
      mul_le_mul_of_nonneg_left ld' (sq_nonneg (1+t))]
  have sq2 : a^2 ≤ (U*σ)^2 := by
    nlinarith only [high,mul_le_mul_of_nonneg_left vhi (sq_nonneg U)]
  exact ⟨(abs_le_of_sq_le_sq' sq1 (by positivity)).2,
    (sub_le_self _ (mul_nonneg D0 h0)).trans (hm.trans (abs_le_of_sq_le_sq' sq2 (mul_nonneg hU hs.le)).2)⟩

/-- Quotient bound on the starting strip for 0 ≤ t ≤ 1/10. -/
theorem correction {p t : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1/4) (t0 : 0 ≤ t) (t1 : t ≤ 1/10) :
    1 ≤ (1-p*(1+t))/((1-t)*(1-p)) ∧
    (1-p*(1+t))/((1-t)*(1-p)) ≤ (1+t)^2 := by
  have den : 0 < (1-t)*(1-p) := mul_pos (by linarith) (by linarith)
  constructor
  · apply (le_div_iff₀ den).mpr
    nlinarith only [mul_nonneg t0 (show 0 ≤ 1-2*p by linarith)]
  · apply (div_le_iff₀ den).mpr
    have h : (1-p)*t*(1+t) ≤ 1 := by
      have hh := mul_le_mul (mul_le_mul (show 1-p ≤ 1 by linarith) t1 t0 (by norm_num))
        (show 1+t ≤ 11/10 by linarith) (by linarith : 0 ≤ 1+t) (by norm_num : (0:ℝ) ≤ 1*(1/10))
      linarith
    nlinarith only [mul_nonneg t0 (sub_nonneg.mpr h)]

end MMSFormal.Edition24.Sextic.Uniform
