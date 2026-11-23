import MMSFormal.PartB_AveragedMoments.FixedSizes.SexticFixedCover
import MMSFormal.PartA_TwoMarkedEntries.Induction.PaddingFixed

namespace MMSFormal.Edition24
variable {α : Type*} [DecidableEq α] {n k : ℕ}

/-- The whole omission rectangle at the five non-boundary sizes. On the
large-maximum side the induction hypothesis is evaluated on the actual n−2 labels. -/
theorem fixed_omission (P : TwoMark.Population α n k) (sizes : FixedInteriorSize n k)
    (ih : Smaller α n) (hM : P.M ≤ 5/4) (hlo : 13/10 ≤ P.D) (hhi : P.D ≤ 19/10) :
    (k:ℝ)/n ≤ P.F := by
  by_cases hsmall : P.M ≤ 7/10
  · apply Sextic.Fixed.small_maximum P _ (by linarith) hlo hhi _ (fun _ => hsmall)
    · rcases sizes with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
    · intro eqn
      rcases sizes with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  · exact fixed_interior_population P sizes ih (le_of_not_ge hsmall) hlo (by linarith)

end MMSFormal.Edition24
