import MMSFormal.PartC_ExactVerification.FixedPairs.ProbabilityFromScore
import MMSFormal.SmallRank.FixedPairs.FixedPointwiseSmall
import MMSFormal.SmallRank.FixedPairs.FixedScores
import MMSFormal.SmallRank.FixedPairs.SmallTwo
import MMSFormal.SmallRank.FixedPairs.FixedAssembly

namespace MMSFormal.Edition24
open Finset MomentTwelve.Archive CoordinateCover
variable {α : Type*} [DecidableEq α] {n k : ℕ}

/-- The small-rank fixed cases use exactly the original complement and
rectangle arguments. Every score and every two-mark row has the current rank. -/
theorem fixed_small (P : TwoMark.Population α n k) (sz : (n,k) ∈ Assembly.fixedPairs)
    (hk : k ≤ 7) (scores : SmallRankScores) : (k:ℝ)/n ≤ P.F := by
  apply Regional.fixed_with_cases P sz hk
  · rintro r hr rfl rfl hM
    apply Spectral.fixed_positive_of_bound r hr P hM
    apply Spectral.fixed_complement_of_matching_checks r hr P
    · intro e he same
      exact e.minorizes (fixed_small_pointwise (Spectral.complement_in_fixed he) (by simpa only [same] using hk)) false
    · intro e he same
      exact scores e (Spectral.complement_in_fixed he) (retain_small (by simpa only [same] using hk))
  · rintro t mem rfl rfl box
    exact fixed_row_checked t mem P box (fixed_small_pointwise mem hk) (scores t mem (retain_small hk))
  · exact fun t mem scope box => TwoMark.Fixed.small_record P t mem scope box

end MMSFormal.Edition24
