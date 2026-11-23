import MMSFormal.Part05StartingInterval.PolynomialBounds.MomentEightScore

namespace MMSFormal.OneMark
open Finset MomentEight TwoMark.Archive

/-- The degree-eight sample polynomial represented by two independent residual
draws. The residual population size, sample size, shift and energy are explicit,
so the same kernel applies to both outcomes of conditioning on a labelled entry. -/
noncomputable def polyKernel (m s : ℕ) (cs : List ℤ) (d H z w : ℝ) : ℝ :=
  ∑ l ∈ range cs.length, shiftCoeff cs d l *
    ((shapeTerms m s l).map (fun e => (e.2:ℝ) * drawKernel e.1 H z w)).sum

end MMSFormal.OneMark
