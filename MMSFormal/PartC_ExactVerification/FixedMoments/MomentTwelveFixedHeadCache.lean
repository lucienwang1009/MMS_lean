import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedHeadPlan

namespace MMSFormal.MomentTwelve.Fixed

open Lean Elab Term in
elab "fixed_head_plan% " t:term : term => do
  let data ← unsafe evalTerm HeadPlan (mkConst ``HeadPlan) t
  return toExpr data

macro "certify_head_plan " r:ident " with " prec:ident " giving " thm:ident : command =>
  `(section
      private noncomputable def $prec : HeadPlan := fixed_head_plan% makeHeadPlan $r
      theorem $thm (hr : $r ∈ Archive.fixedRows) : ScoreBound $r :=
        headPlan_score $r hr $prec (by decide +kernel) (by decide +kernel)
    end)

end MMSFormal.MomentTwelve.Fixed
