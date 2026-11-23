import MMSFormal.Part05StartingInterval.OneMark.ContinuousOneMarkDomain
import MMSFormal.Part05StartingInterval.OneMark.ContinuousOneMarkFormula
import MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkMinorant
import MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkBoxes
import MMSFormal.Part05StartingInterval.PolynomialBounds.OneMarkEightProbability

namespace MMSFormal.OneMark.Continuous

/-- Transfer a cleared-polynomial certificate on the entire continuous box to
the probability of a nonnegative sum for the actual finite population. -/
theorem probability_of_box {α : Type*} [DecidableEq α] {n k : ℕ}
    (r : Row) (hr : r ∈ rows) (P : TwoMark.Population α n k)
    (app : r.applies n k) (domain : r.contains P.M P.D)
    (cert : ∀ p u y z w : ℝ, InBox r.box (coordinates p u y z w) →
      0 ≤ cleared r.polys (10^10) p u y z w) : (k:ℝ)/n ≤ P.F := by
  have rank := P.rank
  have strip := P.four
  have small : (r.uHi:ℝ) ≤ 1/8 := by
    have table : rows.all (fun t => decide (t.uHi ≤ 1/8)) = true := by decide +kernel
    have smallQ : r.uHi ≤ (1/8:ℚ) := of_decide_eq_true (List.all_eq_true.mp table r hr)
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr smallQ
  have kpos : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk : 8 ≤ k := by
    have h := (div_le_div_iff₀ kpos (show (0:ℝ) < 8 by norm_num)).mp (app.2.2.trans small)
    exact_mod_cast (show (8:ℝ) ≤ k by linarith only [h])
  have hn : 9 ≤ n := by omega
  have hkn : k < n := by omega
  obtain ⟨f,support⟩ := physicalFrame r hr P app domain
  apply frame_bound f r.polys (scale := (10:ℝ)^10) (by positivity) hn hkn
    (degree_of_mem r hr) (indicator_bound r hr) support
  intro z w hz hw
  rw [← show ((10^10:ℤ):ℝ) = (10:ℝ)^10 by norm_num]
  apply score_of_cleared n k hn hk hkn r.polys (degree_of_mem r hr) (10^10)
  apply cert
  intro a
  cases a with
  | p => exact ⟨app.1,app.2.1⟩
  | u => exact ⟨by change ((0:ℚ):ℝ) ≤ 1/(k:ℝ); push_cast; positivity, app.2.2⟩
  | mark => exact ⟨domain.1,domain.2.1⟩
  | leftDraw => exact hz
  | rightDraw => exact hw

end MMSFormal.OneMark.Continuous
