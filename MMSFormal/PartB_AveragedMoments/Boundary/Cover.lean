import MMSFormal.PartB_AveragedMoments.Boundary.Spectral
import MMSFormal.PartB_AveragedMoments.Boundary.Omission
import MMSFormal.PartB_AveragedMoments.FixedSizes.SexticFixedCover
import MMSFormal.Part05StartingInterval.NegativePartitions.NegativeComplements

namespace MMSFormal.Edition24.Sextic.Fixed

/-- The complete small-maximum boundary rectangle, with all three
positive-total complement bounds discharged on the actual complement. -/
theorem boundary_small_population {α : Type*} [DecidableEq α] {k : ℕ}
    (P : TwoMark.Population α (4*k+1) k) (hk : k=8 ∨ k=9 ∨ k=10)
    (Mhi : P.M ≤ 9/10) (Dlo : 13/10 ≤ P.D) (Dhi : P.D ≤ 19/10) :
    (k:ℝ)/(4*k+1:ℕ) ≤ P.F := by
  by_cases small : P.M ≤ 7/10
  · by_cases low : P.D ≤ 3/2
    · exact boundary_omission P hk small Dlo low
    · apply small_maximum P (by rcases hk with rfl|rfl|rfl <;> decide +kernel)
        (by linarith) Dlo Dhi (by intro; linarith) (fun _ => small)
  · apply boundary_inclusion P hk (le_of_not_ge small) Mhi
    intro S _ hs ht
    exact boundary_population S k (by omega) (by omega) (by omega) P.x ht.le

end MMSFormal.Edition24.Sextic.Fixed
