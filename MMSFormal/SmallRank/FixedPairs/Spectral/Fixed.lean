import MMSFormal.SmallRank.FixedPairs.Spectral.FixedTable

namespace MMSFormal.Spectral
open MMS.Sampling
open private fixedReady FixedCase.R FixedCase.S FixedCase.B FixedCase.q FixedCase.G FixedCase.A
  FixedCase.Z FixedCase.t from MMSFormal.Part05StartingInterval.FixedPairs.SpectralComparison

set_option maxHeartbeats 0 in
private theorem fixed_checks (r : FixedCase) (hr : r ∈ fixedCases) : fixedReady r := by
  simp only [fixedCases,List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with h|h|h|h|h|h|h|h|h|h|h <;> subst r <;>
    norm_num [fixedReady,FixedCase.Z,FixedCase.t,FixedCase.A,FixedCase.B,FixedCase.S,FixedCase.R,
      FixedCase.G,FixedCase.q,exactOdds,densityOdds,varianceCoeff,fourthCoeff,eigenvalue,
      inclusionRate,Nat.choose,max_def]

theorem fixed_positive_of_bound {α : Type*} [DecidableEq α] (r : FixedCase) (hr : r∈fixedCases)
    (P : TwoMark.Population α r.n r.k) (hm : (r.mark:ℝ)≤P.M)
    (lb : ComplementBound P r.lower) : (r.k:ℝ)/r.n ≤ P.F :=
  fixed_positive_of_checks r (fixed_checks r hr) P hm lb

end MMSFormal.Spectral
