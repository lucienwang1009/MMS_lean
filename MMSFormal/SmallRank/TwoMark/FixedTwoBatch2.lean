import MMSFormal.SmallRank.TwoMark.FixedTwoDomain

namespace MMSFormal.TwoMark.Fixed
open MMSFormal.Certificates.LargeRoot

set_option maxHeartbeats 0
set_option maxRecDepth 100000

universe u

private theorem region17 : Region.Bound.{u} (Region.mk (3/4) 1 (13/8) (46/25)) 30 7 := by
  exact Region.regular ⟨.contact 134 167, .zero, .square 216 75, .contact 149 493⟩ (by decide +kernel)

private theorem region18 : Region.Bound.{u} (Region.mk 1 (5/4) (59/40) (46/25)) 30 7 := by
  exact Region.regular ⟨.contact 120 144, .zero, .square 178 56, .contact 87 117⟩ (by decide +kernel)

private theorem region19 : Region.Bound.{u} (Region.mk (5/4) (3/2) (13/10) (46/25)) 30 7 := by
  apply Region.splitD (3/2)
  · exact Region.regular ⟨.contact 104 132, .zero, .square 163 47, .contact 100 134⟩ (by decide +kernel)
  · apply Region.diagonal (89087/115000)
    · norm_num
    · norm_num [CornerTest, branchParameters]

private theorem region20 : Region.Bound.{u} (Region.mk (3/2) (8/5) (6/5) (46/25)) 30 7 := by
  apply Region.splitD (8/5)
  · apply Region.splitD (7/5)
    · exact Region.regular ⟨.contact 101 115, .zero, .square 156 44, .contact 162 111⟩ (by decide +kernel)
    · exact Region.regular ⟨.contact 72 90, .zero, .square 139 36, .contact 79 106⟩ (by decide +kernel)
  · apply Region.diagonal (89087/115000)
    · norm_num
    · norm_num [CornerTest, branchParameters]

private theorem region21 : Region.Bound.{u} (Region.mk 0 (3/4) (17/10) (46/25)) 31 7 := by
  exact Region.regular ⟨.contact 176 167, .zero, .contact 1165 177, .zero⟩ (by decide +kernel)

private theorem region22 : Region.Bound.{u} (Region.mk (3/4) 1 (13/8) (46/25)) 31 7 := by
  exact Region.regular ⟨.contact 134 168, .zero, .square 211 72, .contact 151 465⟩ (by decide +kernel)

private theorem region23 : Region.Bound.{u} (Region.mk 1 (5/4) (59/40) (46/25)) 31 7 := by
  exact Region.regular ⟨.contact 112 147, .zero, .square 177 55, .contact 92 134⟩ (by decide +kernel)

private theorem region24 : Region.Bound.{u} (Region.mk (5/4) (3/2) (13/10) (46/25)) 31 7 := by
  apply Region.splitD (3/2)
  · exact Region.regular ⟨.contact 108 136, .zero, .square 161 46, .contact 95 131⟩ (by decide +kernel)
  · apply Region.diagonal (7417/10000)
    · norm_num
    · norm_num [CornerTest, branchParameters]

private theorem region25 : Region.Bound.{u} (Region.mk (3/2) (8/5) (6/5) (46/25)) 31 7 := by
  apply Region.splitD (8/5)
  · exact Region.regular ⟨.contact 97 114, .zero, .square 138 35, .contact 57 108⟩ (by decide +kernel)
  · apply Region.diagonal (7417/10000)
    · norm_num
    · norm_num [CornerTest, branchParameters]

private theorem region26 : Region.Bound.{u} (Region.mk 0 (3/4) (17/10) (189/100)) 32 7 := by
  exact Region.regular ⟨.contact 172 169, .zero, .contact 1165 178, .zero⟩ (by decide +kernel)

private theorem region27 : Region.Bound.{u} (Region.mk (3/4) 1 (13/8) (189/100)) 32 7 := by
  exact Region.regular ⟨.contact 135 169, .zero, .square 208 70, .contact 153 547⟩ (by decide +kernel)

private theorem region28 : Region.Bound.{u} (Region.mk 1 (5/4) (59/40) (189/100)) 32 7 := by
  exact Region.regular ⟨.contact 118 149, .zero, .square 175 54, .contact 91 127⟩ (by decide +kernel)

private theorem region29 : Region.Bound.{u} (Region.mk (5/4) (3/2) (13/10) (189/100)) 32 7 := by
  apply Region.splitD (3/2)
  · exact Region.regular ⟨.contact 111 140, .zero, .square 162 47, .contact 100 130⟩ (by decide +kernel)
  · apply Region.diagonal (887/1250)
    · norm_num
    · norm_num [CornerTest, branchParameters]

private theorem region30 : Region.Bound.{u} (Region.mk (3/2) (8/5) (6/5) (189/100)) 32 7 := by
  apply Region.splitD (8/5)
  · exact Region.regular ⟨.contact 100 118, .zero, .square 145 39, .contact 68 114⟩ (by decide +kernel)
  · apply Region.diagonal (887/1250)
    · norm_num
    · norm_num [CornerTest, branchParameters]

private theorem region31 : Region.Bound.{u} (Region.mk 0 (3/4) (17/10) (189/100)) 33 7 := by
  exact Region.regular ⟨.contact 168 171, .zero, .contact 1145 179, .zero⟩ (by decide +kernel)

private theorem region32 : Region.Bound.{u} (Region.mk (3/4) 1 (13/8) (189/100)) 33 7 := by
  exact Region.regular ⟨.contact 135 171, .zero, .square 201 66, .contact 155 572⟩ (by decide +kernel)

def batch2 : List Inventory.Row :=
  [⟨.fixed 30 7, 750, 1000, 1625, 1840⟩,
   ⟨.fixed 30 7, 1000, 1250, 1475, 1840⟩,
   ⟨.fixed 30 7, 1250, 1500, 1300, 1840⟩,
   ⟨.fixed 30 7, 1500, 1600, 1200, 1840⟩,
   ⟨.fixed 31 7, 0, 750, 1700, 1840⟩,
   ⟨.fixed 31 7, 750, 1000, 1625, 1840⟩,
   ⟨.fixed 31 7, 1000, 1250, 1475, 1840⟩,
   ⟨.fixed 31 7, 1250, 1500, 1300, 1840⟩,
   ⟨.fixed 31 7, 1500, 1600, 1200, 1840⟩,
   ⟨.fixed 32 7, 0, 750, 1700, 1890⟩,
   ⟨.fixed 32 7, 750, 1000, 1625, 1890⟩,
   ⟨.fixed 32 7, 1000, 1250, 1475, 1890⟩,
   ⟨.fixed 32 7, 1250, 1500, 1300, 1890⟩,
   ⟨.fixed 32 7, 1500, 1600, 1200, 1890⟩,
   ⟨.fixed 33 7, 0, 750, 1700, 1890⟩,
   ⟨.fixed 33 7, 750, 1000, 1625, 1890⟩]

theorem bound_batch2 {r : Inventory.Row} (hr : r ∈ batch2) {α : Type u} [DecidableEq α]
    {n k : ℕ} (P : Population α n k) (hs : r.scope.applies n k) (h : r.contains P.M P.D) :
    (k:ℝ)/n ≤ P.F := by
  simp only [batch2, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact region_inventory ⟨.fixed 30 7, 750, 1000, 1625, 1840⟩ ⟨(3/4), 1, (13/8), (46/25)⟩ rfl (by decide) (by decide +kernel) (@region17) P hs h
  · exact region_inventory ⟨.fixed 30 7, 1000, 1250, 1475, 1840⟩ ⟨1, (5/4), (59/40), (46/25)⟩ rfl (by decide) (by decide +kernel) (@region18) P hs h
  · exact region_inventory ⟨.fixed 30 7, 1250, 1500, 1300, 1840⟩ ⟨(5/4), (3/2), (13/10), (46/25)⟩ rfl (by decide) (by decide +kernel) (@region19) P hs h
  · exact region_inventory ⟨.fixed 30 7, 1500, 1600, 1200, 1840⟩ ⟨(3/2), (8/5), (6/5), (46/25)⟩ rfl (by decide) (by decide +kernel) (@region20) P hs h
  · exact region_inventory ⟨.fixed 31 7, 0, 750, 1700, 1840⟩ ⟨0, (3/4), (17/10), (46/25)⟩ rfl (by decide) (by decide +kernel) (@region21) P hs h
  · exact region_inventory ⟨.fixed 31 7, 750, 1000, 1625, 1840⟩ ⟨(3/4), 1, (13/8), (46/25)⟩ rfl (by decide) (by decide +kernel) (@region22) P hs h
  · exact region_inventory ⟨.fixed 31 7, 1000, 1250, 1475, 1840⟩ ⟨1, (5/4), (59/40), (46/25)⟩ rfl (by decide) (by decide +kernel) (@region23) P hs h
  · exact region_inventory ⟨.fixed 31 7, 1250, 1500, 1300, 1840⟩ ⟨(5/4), (3/2), (13/10), (46/25)⟩ rfl (by decide) (by decide +kernel) (@region24) P hs h
  · exact region_inventory ⟨.fixed 31 7, 1500, 1600, 1200, 1840⟩ ⟨(3/2), (8/5), (6/5), (46/25)⟩ rfl (by decide) (by decide +kernel) (@region25) P hs h
  · exact region_inventory ⟨.fixed 32 7, 0, 750, 1700, 1890⟩ ⟨0, (3/4), (17/10), (189/100)⟩ rfl (by decide) (by decide +kernel) (@region26) P hs h
  · exact region_inventory ⟨.fixed 32 7, 750, 1000, 1625, 1890⟩ ⟨(3/4), 1, (13/8), (189/100)⟩ rfl (by decide) (by decide +kernel) (@region27) P hs h
  · exact region_inventory ⟨.fixed 32 7, 1000, 1250, 1475, 1890⟩ ⟨1, (5/4), (59/40), (189/100)⟩ rfl (by decide) (by decide +kernel) (@region28) P hs h
  · exact region_inventory ⟨.fixed 32 7, 1250, 1500, 1300, 1890⟩ ⟨(5/4), (3/2), (13/10), (189/100)⟩ rfl (by decide) (by decide +kernel) (@region29) P hs h
  · exact region_inventory ⟨.fixed 32 7, 1500, 1600, 1200, 1890⟩ ⟨(3/2), (8/5), (6/5), (189/100)⟩ rfl (by decide) (by decide +kernel) (@region30) P hs h
  · exact region_inventory ⟨.fixed 33 7, 0, 750, 1700, 1890⟩ ⟨0, (3/4), (17/10), (189/100)⟩ rfl (by decide) (by decide +kernel) (@region31) P hs h
  · exact region_inventory ⟨.fixed 33 7, 750, 1000, 1625, 1890⟩ ⟨(3/4), 1, (13/8), (189/100)⟩ rfl (by decide) (by decide +kernel) (@region32) P hs h

end MMSFormal.TwoMark.Fixed
