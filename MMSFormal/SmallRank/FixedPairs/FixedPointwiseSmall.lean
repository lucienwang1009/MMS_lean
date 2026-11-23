import MMSFormal.SmallRank.FixedMoments.TwelveSigns.FixedBlock0
import MMSFormal.SmallRank.FixedMoments.TwelveSigns.FixedBlock1
import MMSFormal.SmallRank.FixedMoments.TwelveSigns.FixedBlock2
import MMSFormal.SmallRank.FixedMoments.TwelveSigns.FixedBlock3
import MMSFormal.SmallRank.FixedMoments.TwelveSigns.FixedBlock4
import MMSFormal.SmallRank.FixedMoments.TwelveSigns.FixedBlock5
import MMSFormal.SmallRank.FixedMoments.TwelveSigns.FixedBlock6

namespace MMSFormal.Edition24
open MomentTwelve.Archive
open private fixedBlock6Part0 fixedBlock6Part1 fixedBlock6Part2 fixedBlock6Part3
  fixedBlock6Part0_pass fixedBlock6Part1_pass fixedBlock6Part2_pass fixedBlock6Part3_pass
  from MMSFormal.SmallRank.FixedMoments.TwelveSigns.FixedBlock6

set_option maxRecDepth 100000 in
/-- The small-rank rows end after the fourth part of block six, including the
three complement rows. The following parts of block six have higher rank. -/
theorem fixed_small_pointwise {r : FixedRow} (hr : r ∈ fixedRows) (hk : r.k ≤ 7) : r.passes = true := by
  let small := fixedRows.filter (fun t => decide (t.k ≤ 7))
  have mem : r ∈ small := List.mem_filter.mpr ⟨hr,decide_eq_true hk⟩
  have blocks : small = fixedBlock0 ++ fixedBlock1 ++ fixedBlock2 ++ fixedBlock3 ++
      fixedBlock4 ++ fixedBlock5 ++ fixedBlock6Part0 ++ fixedBlock6Part1 ++
      fixedBlock6Part2 ++ fixedBlock6Part3 := by rfl
  have ok : small.all FixedRow.passes = true := by
    simp only [blocks,List.all_append,fixedBlock0_pass,fixedBlock1_pass,fixedBlock2_pass,
      fixedBlock3_pass,fixedBlock4_pass,fixedBlock5_pass,fixedBlock6Part0_pass,
      fixedBlock6Part1_pass,fixedBlock6Part2_pass,fixedBlock6Part3_pass,Bool.and_self]
  exact List.all_eq_true.mp ok r mem

end MMSFormal.Edition24
