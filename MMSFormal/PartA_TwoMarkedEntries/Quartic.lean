import MMSFormal.Part03Sampling.ConditionalBounds

namespace MMSFormal.Edition24
open MMS.Sampling MMS37.Branch

/-- The four-factor AM–GM estimate used for the quartic minorant. -/
private theorem four_product (u v w y : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : 0 ≤ w) (hy : 0 ≤ y) : 256*(u*v*w*y) ≤ (u+v+w+y)^4 := by
  have h₁ : 4*(u*v) ≤ (u+v)^2 := by nlinarith only [sq_nonneg (u-v)]
  have h₂ : 4*(w*y) ≤ (w+y)^2 := by nlinarith only [sq_nonneg (w-y)]
  have hp := mul_le_mul h₁ h₂ (by positivity) (sq_nonneg _)
  have h₃ : 4*((u+v)*(w+y)) ≤ (u+v+w+y)^2 := by
    nlinarith only [sq_nonneg ((u+v)-(w+y))]
  have h₄ := pow_le_pow_left₀ (by positivity) h₃ 2
  linarith only [hp,h₄]

private def quarticValue (a s x : ℝ) := (x-s)*(x+a)^2*(2*a-s-x)

theorem quartic_pointwise {a s : ℝ} (h : |s| < a) (x : ℝ) :
    128*quarticValue a s x ≤ (5*a-3*s)^4 * (if s ≤ x then 1 else 0) := by
  obtain ⟨hl,hr⟩ := abs_lt.mp h
  by_cases hs : s ≤ x
  · rw [if_pos hs,mul_one]
    by_cases ht : x ≤ 2*a-s
    · have hp := four_product (x-s) ((x+a)/2) ((x+a)/2) (2*(2*a-s-x))
          (by linarith) (by linarith) (by linarith) (by linarith)
      convert hp using 1 <;> dsimp only [quarticValue] <;> ring
    · have hn : quarticValue a s x ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sub_nonneg.mpr hs) (sq_nonneg _))
          (by linarith)
      linarith only [hn,show (0:ℝ) ≤ (5*a-3*s)^4 by positivity]
  · rw [if_neg hs,mul_zero]
    have hn : quarticValue a s x ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
        (by linarith)
    linarith

/-- Appendix A. The cubic term cancels before taking the expectation, so only
the first, second and fourth moments of the actual sample statistic are needed. -/
theorem quartic_win {ι : Type*} (S : Finset ι) (j : ℕ) (hj : j ≤ S.card)
    (Z : Finset ι → ℝ) {a s B : ℝ} (h : |s| < a)
    (h₁ : average S j Z = 0) (h₂ : average S j (fun t => Z t ^ 2) = 1)
    (h₄ : average S j (fun t => Z t ^ 4) ≤ B) :
    128*((a-s)^2*(1+a^2)-B+2*a^2-a^4)/(5*a-3*s)^4 ≤ win S j Z (-s) := by
  obtain ⟨hl,hr⟩ := abs_lt.mp h
  have den : 0 < (5*a-3*s)^4 := pow_pos (by linarith) _
  have expand (t : Finset ι) : quarticValue a s (Z t) =
      ((a-s)^2*a^2-a^4) + (2*a*(a-s)^2)*Z t + ((a-s)^2+2*a^2)*Z t^2 +
        (-1)*Z t^4 := by unfold quarticValue; ring
  have hp := average_mono (s := S) (j := j)
    (f := fun t => 128*quarticValue a s (Z t))
    (g := fun t => (5*a-3*s)^4 * (if 0 ≤ -s + Z t then 1 else 0))
    (fun t _ => by simpa only [show (0 ≤ -s + Z t) ↔ s ≤ Z t by constructor <;> intro hx <;> linarith]
                     using quartic_pointwise h (Z t))
  simp_rw [expand] at hp
  simp only [average_mul,average_add,average_const _ _ hj,h₁,h₂,mul_one,mul_zero,add_zero] at hp
  apply (div_le_iff₀ den).mpr
  unfold win
  linarith only [hp,h₄]

/-- The second Cantelli estimate, obtained from the centered square. The
closed win event includes both ties at the threshold. -/
theorem squared_cantelli_win {ι : Type*} (S : Finset ι) (j : ℕ) (hj : j ≤ S.card)
    (Z : Finset ι → ℝ) {z B : ℝ} (hz : 1 < z)
    (h₂ : average S j (fun t => Z t^2) = 1)
    (h₄ : average S j (fun t => Z t^4) ≤ B) :
    (z-1)^2/((z-1)^2+B-1) ≤ win S j Z (Real.sqrt z) := by
  classical
  let Y := fun t => 1 - Z t^2
  let w := average S j (fun t => Y t^2)
  have hw : 0 ≤ w := by
    rw [← average_const S j hj 0]
    exact average_mono (fun _ _ => sq_nonneg _)
  have hY : average S j Y = 0 := by
    dsimp only [Y]
    simp_rw [sub_eq_add_neg, ← neg_one_mul (Z _ ^ 2)]
    rw [average_add,average_const _ _ hj,average_mul,h₂]
    norm_num
  have he (t : Finset ι) : Y t^2 = 1 + (-2)*Z t^2 + Z t^4 := by dsimp [Y]; ring
  have hw' : w ≤ B-1 := by
    dsimp only [w]; simp_rw [he]
    rw [average_add,average_add,average_const _ _ hj,average_mul,h₂]
    linarith
  have lower := cantelli_lower S j hj Y (sub_pos.mpr hz) hw hY (rfl : _ = w)
  have denom : 0 < (z-1)^2 + w := by nlinarith only [sq_pos_of_pos (sub_pos.mpr hz),hw]
  calc
    _ ≤ (z-1)^2/((z-1)^2+w) := by
      apply div_le_div_of_nonneg_left (sq_nonneg _) denom
      linarith
    _ ≤ _ := lower
    _ ≤ _ := by
      apply average_mono
      intro t _
      dsimp only [Y]
      have hs := Real.sq_sqrt (show 0 ≤ z by linarith)
      have hn := Real.sqrt_nonneg z
      split_ifs with h₁ h₀ h₀ <;> try norm_num
      have hp := mul_pos (show 0 < -Z t - Real.sqrt z by linarith)
        (show 0 < -Z t + Real.sqrt z by linarith)
      nlinarith

end MMSFormal.Edition24
