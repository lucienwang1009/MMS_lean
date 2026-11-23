import MMSFormal.PartB_AveragedMoments.FixedSizes.SexticFixed

namespace MMSFormal.Edition24.Sextic.Fixed

private def boundaryOmit (k : ℕ) (upper : Bool) : Row :=
  ⟨4*k+1,k,if upper then 137/100 else 13/10,if upper then 3/2 else 137/100,
   7/10,if upper then 42/100 else 39/100,if upper then 88/100 else 83/100,5/4,7/2⟩

set_option maxRecDepth 8000 in
private theorem boundary_pass {k : ℕ} (hk : k=8 ∨ k=9 ∨ k=10) (u : Bool) :
    (boundaryOmit k u).test = true := by
  rcases hk with rfl|rfl|rfl <;> cases u <;> decide +kernel

/-- The two additional small-maximum omission intervals for each of the
three 4k+1 boundary sizes. -/
theorem boundary_omission {α : Type*} [DecidableEq α] {k : ℕ}
    (P : TwoMark.Population α (4*k+1) k) (hk : k=8 ∨ k=9 ∨ k=10)
    (hm : P.M ≤ 7/10) (lo : 13/10 ≤ P.D) (hi : P.D ≤ 3/2) : (k:ℝ)/(4*k+1:ℕ) ≤ P.F := by
  by_cases mid : P.D ≤ 137/100
  · apply Row.population (r := boundaryOmit k false) (boundary_pass hk false) P <;>
      norm_num [boundaryOmit] <;> assumption
  · apply Row.population (r := boundaryOmit k true) (boundary_pass hk true) P <;>
      norm_num [boundaryOmit] <;> first | assumption | linarith

end MMSFormal.Edition24.Sextic.Fixed
