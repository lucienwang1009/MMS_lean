import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedProjection
import Lean.Elab.Term

namespace MMSFormal.MomentTwelve.Fixed

open Lean Elab Term in
elab "fixed_projection% " t:term : term => do
  let data ← unsafe evalTerm Projection (mkConst ``Projection) t
  return toExpr data

/-- Check the support transformation and the thirteen integer control rows. -/
macro "certify_projected " r:ident " with " prec:ident " giving " thm:ident : command =>
  `(section
      private noncomputable def $prec : Projection := fixed_projection% makeProjection $r
      theorem $thm (hr : $r ∈ Archive.fixedRows) : ScoreBound $r :=
        projection_score $r hr $prec (by decide +kernel) (by decide +kernel)
    end)

end MMSFormal.MomentTwelve.Fixed
