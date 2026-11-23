import MMSFormal.SmallRank.TwoMark.FixedTwoDomain

namespace MMSFormal.TwoMark.Fixed
open MMSFormal.Certificates.LargeRoot

set_option maxHeartbeats 0
set_option maxRecDepth 100000

universe u

private theorem region49 : Region.Bound.{u} (Region.mk (5/4) (3/2) (13/10) (46/25)) 22 5 := by
  apply Region.splitD (3/2)
  · exact Region.regular ⟨.contact 105 133, .zero, .square 162 47, .contact 94 130⟩ (by decide +kernel)
  · apply Region.diagonal (39326/53125)
    · norm_num
    · norm_num [CornerTest, branchParameters]

private theorem region50 : Region.Bound.{u} (Region.mk (3/2) (8/5) (6/5) (46/25)) 22 5 := by
  apply Region.splitD (8/5)
  · apply Region.splitD (7/5)
    · exact Region.regular ⟨.contact 103 115, .zero, .square 153 43, .contact 322 109⟩ (by decide +kernel)
    · exact Region.regular ⟨.contact 74 92, .zero, .square 136 34, .contact 96 163⟩ (by decide +kernel)
  · apply Region.diagonal (39326/53125)
    · norm_num
    · norm_num [CornerTest, branchParameters]

private theorem region51 : Region.Bound.{u} (Region.mk 0 (3/4) (17/10) (189/100)) 23 5 := by
  exact Region.regular ⟨.contact 168 168, .zero, .contact 1152 174, .zero⟩ (by decide +kernel)

private theorem region52 : Region.Bound.{u} (Region.mk (3/4) 1 (13/8) (189/100)) 23 5 := by
  exact Region.regular ⟨.contact 135 167, .zero, .square 211 72, .contact 148 1114⟩ (by decide +kernel)

private theorem region53 : Region.Bound.{u} (Region.mk 1 (5/4) (59/40) (189/100)) 23 5 := by
  exact Region.regular ⟨.contact 119 146, .zero, .square 177 55, .contact 87 116⟩ (by decide +kernel)

private theorem region54 : Region.Bound.{u} (Region.mk (5/4) (3/2) (13/10) (189/100)) 23 5 := by
  apply Region.splitD (3/2)
  · exact Region.regular ⟨.contact 109 137, .zero, .square 161 46, .contact 103 134⟩ (by decide +kernel)
  · apply Region.diagonal (313309/450000)
    · norm_num
    · norm_num [CornerTest, branchParameters]

private theorem region55 : Region.Bound.{u} (Region.mk (3/2) (8/5) (6/5) (189/100)) 23 5 := by
  apply Region.splitD (8/5)
  · exact Region.regular ⟨.contact 99 117, .zero, .square 136 34, .contact 82 125⟩ (by decide +kernel)
  · apply Region.diagonal (313309/450000)
    · norm_num
    · norm_num [CornerTest, branchParameters]

def batch4 : List Inventory.Row :=
  [⟨.fixed 22 5, 1250, 1500, 1300, 1840⟩,
   ⟨.fixed 22 5, 1500, 1600, 1200, 1840⟩,
   ⟨.fixed 23 5, 0, 750, 1700, 1890⟩,
   ⟨.fixed 23 5, 750, 1000, 1625, 1890⟩,
   ⟨.fixed 23 5, 1000, 1250, 1475, 1890⟩,
   ⟨.fixed 23 5, 1250, 1500, 1300, 1890⟩,
   ⟨.fixed 23 5, 1500, 1600, 1200, 1890⟩]

theorem bound_batch4 {r : Inventory.Row} (hr : r ∈ batch4) {α : Type u} [DecidableEq α]
    {n k : ℕ} (P : Population α n k) (hs : r.scope.applies n k) (h : r.contains P.M P.D) :
    (k:ℝ)/n ≤ P.F := by
  simp only [batch4, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact region_inventory ⟨.fixed 22 5, 1250, 1500, 1300, 1840⟩ ⟨(5/4), (3/2), (13/10), (46/25)⟩ rfl (by decide) (by decide +kernel) (@region49) P hs h
  · exact region_inventory ⟨.fixed 22 5, 1500, 1600, 1200, 1840⟩ ⟨(3/2), (8/5), (6/5), (46/25)⟩ rfl (by decide) (by decide +kernel) (@region50) P hs h
  · exact region_inventory ⟨.fixed 23 5, 0, 750, 1700, 1890⟩ ⟨0, (3/4), (17/10), (189/100)⟩ rfl (by decide) (by decide +kernel) (@region51) P hs h
  · exact region_inventory ⟨.fixed 23 5, 750, 1000, 1625, 1890⟩ ⟨(3/4), 1, (13/8), (189/100)⟩ rfl (by decide) (by decide +kernel) (@region52) P hs h
  · exact region_inventory ⟨.fixed 23 5, 1000, 1250, 1475, 1890⟩ ⟨1, (5/4), (59/40), (189/100)⟩ rfl (by decide) (by decide +kernel) (@region53) P hs h
  · exact region_inventory ⟨.fixed 23 5, 1250, 1500, 1300, 1890⟩ ⟨(5/4), (3/2), (13/10), (189/100)⟩ rfl (by decide) (by decide +kernel) (@region54) P hs h
  · exact region_inventory ⟨.fixed 23 5, 1500, 1600, 1200, 1890⟩ ⟨(3/2), (8/5), (6/5), (189/100)⟩ rfl (by decide) (by decide +kernel) (@region55) P hs h

end MMSFormal.TwoMark.Fixed
