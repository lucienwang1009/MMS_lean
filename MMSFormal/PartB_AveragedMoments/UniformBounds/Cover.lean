import MMSFormal.PartB_AveragedMoments.UniformBounds.Table
import MMSFormal.PartB_AveragedMoments.UniformBounds.UniformInterior

namespace MMSFormal.Edition24.Sextic.Uniform
open private lower p from MMSFormal.PartB_AveragedMoments.UniformBounds.Data

noncomputable def upperDepth : OmitBand → ℝ | .lower => 184/100 | .middle => 19/10 | .upper => 189/100

/-- The twelve local inequalities cover the three continuous small-maximum
regions, with closed endpoints in both density and minimum magnitude. -/
theorem small_maximum {α : Type*} [DecidableEq α] {n k : ℕ} (band : OmitBand)
    (P : TwoMark.Population α n k) (K : band.rank ≤ k)
    (hl : band.lo ≤ (k:ℝ)/n) (hu : (k:ℝ)/n ≤ band.hi) (hM : P.M ≤ band.start)
    (hD : band.depth ≤ P.D) (hD' : P.D ≤ upperDepth band) : (k:ℝ)/n ≤ P.F := by
  cases band <;> norm_num [OmitBand.rank,OmitBand.lo,OmitBand.hi,OmitBand.start,OmitBand.depth,upperDepth] at *
  · by_cases Dlo : P.D ≤ 8/5
    · by_cases mid : (k:ℝ)/n ≤ 2/9 + 2/144
      · by_cases left : (k:ℝ)/n ≤ 2/9+1/144
        · apply population 0 P <;> norm_num [show row 0 = lower 0 1 (3/2) (8/5) (42/100) (97/100) by rfl,lower,p] <;> first | assumption | linarith
        · apply population 1 P <;> norm_num [show row 1 = lower 1 2 (3/2) (8/5) (44/100) (98/100) by rfl,lower,p] <;> first | assumption | linarith
      · by_cases right : (k:ℝ)/n ≤ 2/9+3/144
        · apply population 2 P <;> norm_num [show row 2 = lower 2 3 (3/2) (8/5) (45/100) (99/100) (6/5) by rfl,lower,p] <;> first | assumption | linarith
        · apply population 3 P <;> norm_num [show row 3 = lower 3 4 (3/2) (8/5) (47/100) 1 (6/5) by rfl,lower,p] <;> first | assumption | linarith
    · by_cases Dmid : P.D ≤ 17/10
      · by_cases mid : (k:ℝ)/n ≤ 2/9+2/144
        · apply population 4 P <;> norm_num [show row 4 = lower 0 2 (8/5) (17/10) (47/100) (104/100) by rfl,lower,p] <;> first | assumption | linarith
        · apply population 5 P <;> norm_num [show row 5 = lower 2 4 (8/5) (17/10) (51/100) (107/100) by rfl,lower,p] <;> first | assumption | linarith
      · by_cases mid : (k:ℝ)/n ≤ 2/9+2/144
        · apply population 6 P <;> norm_num [show row 6 = lower 0 2 (17/10) (184/100) (53/100) (117/100) by rfl,lower,p] <;> first | assumption | linarith
        · apply population 7 P <;> norm_num [show row 7 = lower 2 4 (17/10) (184/100) (58/100) (121/100) by rfl,lower,p] <;> first | assumption | linarith
  · by_cases Dmid : P.D ≤ 17/10
    · apply population 8 P <;> norm_num [show row 8 = ⟨4/19,2/9,9,3/2,17/10,3/5,39/100,88/100,5/4,7/2⟩ by rfl,lower,p] <;> first | assumption | linarith
    · apply population 9 P <;> norm_num [show row 9 = ⟨4/19,2/9,9,17/10,19/10,3/5,49/100,103/100,5/4,13/4⟩ by rfl,lower,p] <;> first | assumption | linarith
  · by_cases Dmid : P.D ≤ 17/10
    · apply population 10 P <;> norm_num [show row 10 = ⟨1/5,4/19,8,31/20,17/10,3/5,39/100,86/100,4/3,4⟩ by rfl,lower,p] <;> first | assumption | linarith
    · apply population 11 P <;> norm_num [show row 11 = ⟨1/5,4/19,8,17/10,189/100,3/5,46/100,99/100,5/4,7/2⟩ by rfl,lower,p] <;> first | assumption | linarith

end MMSFormal.Edition24.Sextic.Uniform
