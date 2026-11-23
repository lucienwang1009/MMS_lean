import MMSFormal.PartA_TwoMarkedEntries.ConditionalBounds.UpperTwoCorner

namespace MMSFormal.Complement
open Finset MMS.Sampling MMS37.Population
open private no_mark from MMSFormal.PartA_TwoMarkedEntries.ConditionalBounds.UpperTwoCorner

private theorem moment_coefficients {m k : ℕ} (hk : 2 ≤ k) (lo : 3*k ≤ m) (hi : m ≤ 4*k) :
    (1:ℝ)/6 ≤ fourthCoeff m k ∧ fourthCoeff m k ≤ varianceCoeff m k := by
  have K : (2:ℝ) ≤ k := by exact_mod_cast hk
  have M : (6:ℝ) ≤ m := by exact_mod_cast (show 6 ≤ m by omega)
  have low : 3*(k:ℝ) ≤ m := by exact_mod_cast lo
  have high : (m:ℝ) ≤ 4*k := by exact_mod_cast hi
  have d₁ : 0 < ((m:ℝ)-2)*(m-3) := mul_pos (by linarith) (by linarith)
  have d₂ : 0 < (m:ℝ)*(m-1) := mul_pos (by linarith) (by linarith)
  unfold fourthCoeff varianceCoeff
  constructor
  · apply (le_div_iff₀ d₁).mpr
    let w := 4*(k:ℝ)-m
    have W : 0 ≤ w := sub_nonneg.mpr high
    have W' : w ≤ k := by dsimp [w]; linarith
    have poly : 0 ≤ 2*(k:ℝ)*(k-2)+w*(2*k-w+1) :=
      add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg W (by linarith))
    dsimp [w] at poly
    nlinarith only [poly]
  · apply (div_le_div_iff₀ d₁ d₂).mpr
    let z := (k:ℝ)-2
    let w := (m:ℝ)-3*k
    have hz : 0 ≤ z := sub_nonneg.mpr K
    have hw : 0 ≤ w := sub_nonneg.mpr low
    have poly : 0 ≤ w^3+5*w^2*z+8*w^2+7*w*z^2+22*w*z+17*w+3*z^3+12*z^2+15*z+6 := by positivity
    dsimp [z,w] at poly
    nlinarith only [poly]

/-- Any nonnegative-total complement in the starting strip, before any cap on
its individual coordinates. This includes the constant-population case. -/
theorem universal {α : Type*} [DecidableEq α] (s : Finset α) (x : α → ℝ) {k : ℕ}
    (hk : 2 ≤ k) (lo : 3*k ≤ s.card) (hi : s.card ≤ 4*k) (ht : 0 ≤ ∑ i ∈ s, x i) :
    (1547:ℝ)/10000 ≤ success s k x := by
  rw [success_eq_branchProb,branchProb_recenter]
  have e := moment_coefficients hk lo hi
  apply no_mark s (center s x) (by omega) (by omega) (by omega) (center_sum s x (by omega))
    (by simpa only [zero_add] using div_nonneg (mul_nonneg (Nat.cast_nonneg k) ht) (Nat.cast_nonneg s.card))
    (by norm_num) (by norm_num) <;> linarith only [e.1,e.2]

end MMSFormal.Complement
