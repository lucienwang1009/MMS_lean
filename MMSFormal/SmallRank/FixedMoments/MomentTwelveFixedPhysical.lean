import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedDomain

namespace MMSFormal.MomentTwelve.Fixed
open Archive

def MarkedVerified : List FixedRow → Prop
  | [] => True
  | r::rs => (r ∈ fixedRows → r.mark.isSome = true → ScoreBound r) ∧ MarkedVerified rs

theorem MarkedVerified.get {rs : List FixedRow} (ok : MarkedVerified rs) (r : FixedRow)
    (hr : r ∈ rs) (ha : r ∈ fixedRows) (marked : r.mark.isSome = true) : ScoreBound r := by
  induction rs with
  | nil => simp at hr
  | cons a rs ih =>
    rcases List.mem_cons.mp hr with rfl | hs
    · exact ok.1 ha marked
    · exact ih ok.2 hs

end MMSFormal.MomentTwelve.Fixed
