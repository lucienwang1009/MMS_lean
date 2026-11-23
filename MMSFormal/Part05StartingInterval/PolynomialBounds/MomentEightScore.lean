import MMSFormal.Part05StartingInterval.PolynomialBounds.MomentEightDraws
import MMSFormal.PartC_ExactVerification.MomentIdentities.MomentEightShapes
import MMSFormal.PartA_TwoMarkedEntries.ConditionalBounds.LargeRootSlice

namespace MMSFormal.TwoMark.Archive
open Finset MMSFormal.MomentEight Certificates.LargeRoot

noncomputable def shiftCoeff (cs : List ℤ) (a : ℝ) (l : ℕ) : ℝ :=
  ∑ r ∈ Finset.range cs.length, if l ≤ r then
    ((cs.getD r 0 : ℤ):ℝ) * r.choose l * a^(r-l) else 0

end MMSFormal.TwoMark.Archive
