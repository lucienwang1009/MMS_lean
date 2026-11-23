import MMSFormal.PartC_ExactVerification.Archive.TwelveArchive

namespace MMSFormal.Edition24
open MomentTwelve.Archive

/-- The original small-rank proof uses rows only at these ranks. -/
def smallRankRow (r : FixedRow) : Bool := decide (r.k ≤ 7)

theorem retain_small {r : FixedRow} (h : r.k ≤ 7) : smallRankRow r = true := decide_eq_true h

end MMSFormal.Edition24
