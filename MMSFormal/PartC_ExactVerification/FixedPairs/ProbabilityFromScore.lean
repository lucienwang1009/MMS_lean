import MMSFormal.PartC_ExactVerification.Covers.CoordinateCover
import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedDomain
import MMSFormal.PartC_ExactVerification.Minorants.TwelveSigns.Common

namespace MMSFormal.Edition24
open Finset MMS.Sampling MomentTwelve.Archive MomentTwelve.Fixed CoordinateCover
set_option maxRecDepth 50000 in
private theorem fixed_targets : fixedRows.all (fun r =>
    decide (4*r.k < r.n → (r.k:ℚ)/r.n ≤ r.target)) = true := by decide +kernel


/-- Transfer a single fixed-size row to the genuine population using its own
pointwise polynomial checks and its own moment score. -/
theorem fixed_row_checked {α : Type*} [DecidableEq α]
    (r : FixedRow) (hr : r ∈ fixedRows) (P : TwoMark.Population α r.n r.k)
    (box : (oneBox r.mark r.lo r.hi).contains P.M P.D)
    (pointwise : r.passes = true) (score : ScoreBound r) : (r.k:ℝ)/r.n ≤ P.F := by
  have target := of_decide_eq_true (List.all_eq_true.mp fixed_targets r hr) P.four
  have bound : (r.k:ℝ)/r.n ≤ r.target := by
    simpa only [Rat.cast_div,Rat.cast_natCast] using (Rat.cast_le (K:=ℝ)).mpr target
  apply bound.trans
  obtain ⟨hn,hk,positive,deg0,deg1⟩ := parameters r hr
  cases which : r.mark with
  | some pair =>
    obtain ⟨a,b⟩ := pair
    rw [which] at box
    obtain ⟨x,f,hlo,hhi,support⟩ := marked_frame r hr which P (marked_bounds box)
    apply marked_bound r a b which f ⟨hlo,hhi⟩ support hn hk positive _ (r.minorizes pointwise) score
    intro v
    cases v <;> assumption
  | none =>
    rw [which] at box
    have unit := P.unitVariance
    rw [P.size] at unit
    have energy : powerSum P.x P.s 2 = totalEnergy r := by
      rw [energy_eq]
      have ne : varianceCoeff r.n r.k ≠ 0 := by intro z; simp [z] at unit
      exact (eq_div_iff ne).mpr (by simpa [powerSum,mul_comm] using unit)
    exact unmarked_bound r which P.s P.x P.size P.centered energy (unmarked_support P box)
      (by omega) hk.le positive deg0 (r.minorizes pointwise false) score

end MMSFormal.Edition24
