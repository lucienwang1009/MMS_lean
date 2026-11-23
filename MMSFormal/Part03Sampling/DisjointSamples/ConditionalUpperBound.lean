import MMSFormal.Part03Sampling.DisjointSamples.Comparison

namespace MMSFormal.Spectral
open MMS.Sampling
variable {α : Type*} [DecidableEq α]

/-- Scalar form of the covariance comparison, keeping separate first- and
higher-degree eigenvalue bounds. -/
private theorem conditional_scalar {a b J W B q R S : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (hb : 0 ≤ b) (hz : b ≤ q*a) (hz' : q*a ≤ 1/2) (hB : 1 ≤ B)
    (hS : 0 ≤ S) (hRS : 2*S ≤ R)
    (joint_bound : (J-a*b)^2 ≤ a*(1-a)*(R*W+S*(b*(1-b)-W)))
    (projection_bound : W ≤ b*(b+Real.sqrt ((B-1)*b*(1-b)))) :
    J/a ≤ q*a + Real.sqrt (q*(1-a)*
      (S+(R-2*S)*(q*a)+(R-S)*Real.sqrt ((B-1)*(q*a)*(1-q*a)))) := by
  let z := q*a
  let root := fun t : ℝ => Real.sqrt ((B-1)*t*(1-t))
  let G := S+(R-2*S)*z + (R-S)*root z
  change J/a ≤ z + Real.sqrt (q*(1-a)*G)
  have hz0 : 0 ≤ z := hb.trans hz
  have hR : 0 ≤ R-S := by linarith
  have hR2 : 0 ≤ R-2*S := by linarith
  have roots : root b ≤ root z := by
    apply Real.sqrt_le_sqrt
    change (B-1)*b*(1-b) ≤ (B-1)*z*(1-z)
    rw [mul_assoc,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hB)
    have hsum : 0 ≤ 1-(b+z) := by change q*a ≤ 1/2 at hz'; dsimp [z] at *; linarith
    nlinarith only [mul_nonneg (sub_nonneg.mpr hz) hsum]
  have hG : 0 ≤ G := add_nonneg (add_nonneg hS (mul_nonneg hR2 hz0))
    (mul_nonneg hR (Real.sqrt_nonneg _))
  have v : R*W+S*(b*(1-b)-W) ≤ z*G := by
    calc
      _ = S*b*(1-b)+(R-S)*W := by ring
      _ ≤ S*b*(1-b)+(R-S)*(b*(b+root b)) :=
        add_le_add_left (mul_le_mul_of_nonneg_left projection_bound hR) _
      _ = b*(S+(R-2*S)*b+(R-S)*root b) := by ring
      _ ≤ b*G := mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left hz hR2) _)
          (mul_le_mul_of_nonneg_left roots hR)) hb
      _ ≤ _ := mul_le_mul_of_nonneg_right hz hG
  have squared : (J/a-b)^2 ≤ q*(1-a)*G := by
    apply le_of_mul_le_mul_right (a:=a^2) _ (sq_pos_of_pos ha)
    calc
      _ = (J-a*b)^2 := by field_simp <;> ring
      _ ≤ _ := joint_bound
      _ ≤ a*(1-a)*(z*G) := mul_le_mul_of_nonneg_left v (mul_nonneg ha.le (sub_nonneg.mpr ha'))
      _ = _ := by dsimp [z]; ring
  linarith only [Real.le_sqrt_of_sq_le squared,hz]

/-- Upper bound on the conditional probability of the s-layer event E given
the r-layer event A for actual uniform disjoint draws. Numerical values of R
and S can be replaced by larger certified bounds. -/
theorem conditional_upper {U : Finset α} {r s : ℕ} (hrs : r+s ≤ U.card) (hU : 4 ≤ U.card)
    (A : Shell U r) (E : Shell U s) (evA : ∀ X, A X=0 ∨ A X=1) (evE : ∀ Y, E Y=0 ∨ E Y=1)
    (q R S B : ℝ) (hR : eigenvalue U.card r s 1 ≤ R) (hS : eigenvalue U.card r s 2 ≤ S)
    (hRS : 2*S ≤ R) (hB : 1 ≤ B)
    (h1 : 3*fourthCoeff U.card s ≤ B*varianceCoeff U.card s)
    (h2 : 1-3*fourthCoeff U.card s ≤ B*varianceCoeff U.card s)
    (ha : 0 < mean A) (hz : mean E ≤ q*mean A) (hz' : q*mean A ≤ 1/2) :
    let a := mean A
    let z := q*a
    joint A E / a ≤ z + Real.sqrt (q*(1-a)*
      (S+(R-2*S)*z+(R-S)*Real.sqrt ((B-1)*z*(1-z)))) := by
  letI := layer_nonempty (U:=U) (s:=r) (by omega)
  have ha' : mean A ≤ 1 := by
    rw [←mean_const (ι:=Layer U r) 1]
    exact mean_mono fun X => (evA X).elim (fun e => by simp [e]) (fun e => by simp [e])
  have hb : 0 ≤ mean E := mean_nonneg fun Y =>
    (evE Y).elim (fun e => by simp [e]) (fun e => by simp [e])
  exact conditional_scalar ha ha' hb hz hz' hB ((eigenvalue_nonneg ..).trans hS) hRS
    (joint_covariance hrs A E evA evE R S hR hS)
    (projection_bound E B hU (by omega) hB evE h1 h2)

end MMSFormal.Spectral
