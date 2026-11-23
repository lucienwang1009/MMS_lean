import MMSFormal.SmallRank.FixedMoments.MomentTwelveFixedMarked
import MMSFormal.SmallRank.FixedMoments.FixedZero.Batch0
import MMSFormal.SmallRank.FixedMoments.FixedZero.Batch1
import MMSFormal.SmallRank.FixedMoments.FixedZero.Batch2
import MMSFormal.SmallRank.FixedMoments.FixedZero.Batch3
import MMSFormal.SmallRank.FixedMoments.FixedZero.Batch4
import MMSFormal.SmallRank.FixedMoments.FixedZero.Batch5

namespace MMSFormal.Edition24
open MomentTwelve.Archive MomentTwelve.Fixed

def SmallRankScores : Prop := ∀ r ∈ fixedRows, smallRankRow r = true → ScoreBound r

private def zeroRows := fixedRows.filter (fun r => smallRankRow r && r.mark.isNone)

set_option maxRecDepth 100000 in
private theorem zeroChecked : zeroRows.all zeroPass = true := by
  rw [show zeroRows = [f22k5r0,f23k5r0,f25k6r0,f19k6r0,f29k6r0,
      f29k7r0,f22k7r0,f30k7r0,f23k7r0,f31k7r0,f32k7r0,f33k7r0,f34k7r0] from rfl]
  simp only [List.all_cons,List.all_nil,Bool.and_self,
    zero_f22k5r0,zero_f23k5r0,zero_f25k6r0,zero_f19k6r0,zero_f29k6r0,
    zero_f29k7r0,zero_f22k7r0,zero_f30k7r0,zero_f23k7r0,zero_f31k7r0,
    zero_f32k7r0,zero_f33k7r0,zero_f34k7r0]

theorem small_rank_scores : SmallRankScores := by
  intro r hr keep
  by_cases zero : r.mark = none
  · apply zeroPass_sound r hr zero
    exact List.all_eq_true.mp zeroChecked r (List.mem_filter.mpr ⟨hr,by simp [keep,zero]⟩)
  · exact small_marked_score r hr keep zero

end MMSFormal.Edition24
