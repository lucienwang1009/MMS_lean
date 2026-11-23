import MMSFormal.PartA_TwoMarkedEntries.ConditionalBounds.LargeRootData

namespace MMSFormal.TwoMark.Archive

/-- Horner evaluation of the integer polynomial on an actual sample sum. -/
def value (cs : List ℤ) (x : ℝ) : ℝ := cs.foldr (fun c y => (c:ℝ) + x*y) 0

end MMSFormal.TwoMark.Archive
