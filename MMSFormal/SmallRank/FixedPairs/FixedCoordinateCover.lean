import MMSFormal.PartC_ExactVerification.Covers.CoordinateCover
import MMSFormal.PartC_ExactVerification.Archive.TwelveArchive
import MMSFormal.SmallRank.TwoMark.TwoMarkInventory
import MMSFormal.Part05StartingInterval.StartingPairs

namespace MMSFormal.CoordinateCover
open MomentTwelve.Archive

def twoBox (r : TwoMark.Inventory.Row) : Rect :=
  ⟨r.mLo/1000,r.mHi/1000,r.dLo/1000,r.dHi/1000⟩

def fixedNegative (n k : ℕ) : ℚ := if 2*n ≤ 9*k then 46/25 else 189/100

private def fixedTiles (n k : ℕ) : List Rect :=
  ((fixedRows.filter fun r => r.n == n && r.k == k).map fun r => oneBox r.mark r.lo r.hi) ++
  ((TwoMark.Inventory.fixedStairs.filter fun r => decide (r.scope = .fixed n k)).map twoBox)

def fixedFrame (n k : ℕ) : Rect := ⟨0,8/5,0,fixedNegative n k⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem fixed_table : (Assembly.fixedPairs.filter (fun w => decide (w.2 ≤ 7))).all (fun v =>
    verify (fixedTiles v.1 v.2) (fixedFrame v.1 v.2) 64) = true := by decide +kernel

theorem fixed_cover {n k : ℕ} (hsize : (n,k) ∈ Assembly.fixedPairs) (hk : k ≤ 7) {M D : ℝ}
    (dom : (fixedFrame n k).contains M D) :
    (∃ r ∈ fixedRows, r.n = n ∧ r.k = k ∧ (oneBox r.mark r.lo r.hi).contains M D) ∨
    (∃ r ∈ TwoMark.Inventory.fixedStairs, r.scope = .fixed n k ∧ r.contains M D) := by
  obtain ⟨a,ha,box⟩ := verify_sound _ _ _ (List.all_eq_true.mp fixed_table (n,k) (List.mem_filter.mpr ⟨hsize, decide_eq_true hk⟩)) dom
  simp only [fixedTiles,List.mem_append] at ha
  rcases ha with one | two
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp one
    simp only [List.mem_filter,Bool.and_eq_true,beq_iff_eq] at hr
    exact Or.inl ⟨r,hr.1,hr.2.1,hr.2.2,box⟩
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp two
    simp only [List.mem_filter,decide_eq_true_eq] at hr
    exact Or.inr ⟨r,hr.1,hr.2,by simpa [Rect.contains,twoBox,TwoMark.Inventory.Row.contains] using box⟩

end MMSFormal.CoordinateCover
