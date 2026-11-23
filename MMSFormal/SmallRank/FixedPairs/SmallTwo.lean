import MMSFormal.SmallRank.TwoMark.FixedTwoBatch1
import MMSFormal.SmallRank.TwoMark.FixedTwoBatch2
import MMSFormal.SmallRank.TwoMark.FixedTwoBatch3
import MMSFormal.SmallRank.TwoMark.FixedTwoBatch4

namespace MMSFormal.TwoMark.Fixed

theorem small_record {α : Type*} [DecidableEq α] {n k : ℕ} (P : Population α n k)
    (r : Inventory.Row) (mem : r ∈ Inventory.fixedStairs) (scope : r.scope = .fixed n k)
    (box : r.contains P.M P.D) : (k:ℝ)/n ≤ P.F := by
  have table : Inventory.fixedStairs = ((batch1 ++ batch2) ++ batch3) ++ batch4 := by decide +kernel
  rw [table] at mem
  have app : r.scope.applies n k := by rw [scope]; exact ⟨rfl,rfl⟩
  simp only [List.mem_append] at mem
  rcases mem with ((a | b) | c) | d
  · exact bound_batch1 a P app box
  · exact bound_batch2 b P app box
  · exact bound_batch3 c P app box
  · exact bound_batch4 d P app box

end MMSFormal.TwoMark.Fixed
