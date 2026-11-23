import MMSFormal.SmallRank.TwoMark.FixedTwoDomain

namespace MMSFormal.TwoMark.Fixed
open MMSFormal.Certificates.LargeRoot

set_option maxHeartbeats 0
set_option maxRecDepth 100000

universe u

private theorem region1 : Region.Bound.{u} (Region.mk 0 (3/4) (17/10) (46/25)) 25 6 := by
  exact Region.regular ⟨.contact 189 162, .zero, .contact 1184 172, .zero⟩ (by decide +kernel)

private theorem region2 : Region.Bound.{u} (Region.mk (3/4) 1 (13/8) (46/25)) 25 6 := by
  exact Region.regular ⟨.contact 127 163, .zero, .square 222 79, .contact 143 376⟩ (by decide +kernel)

private theorem region3 : Region.Bound.{u} (Region.mk 1 (5/4) (59/40) (46/25)) 25 6 := by
  exact Region.regular ⟨.contact 139 142, .zero, .square 181 58, .contact 82 108⟩ (by decide +kernel)

private theorem region4 : Region.Bound.{u} (Region.mk (5/4) (3/2) (13/10) (46/25)) 25 6 := by
  apply Region.splitD (3/2)
  · exact Region.regular ⟨.contact 100 128, .zero, .square 153 42, .contact 99 133⟩ (by decide +kernel)
  · apply Region.diagonal (151821/190000)
    · norm_num
    · norm_num [CornerTest, branchParameters]

private theorem region5 : Region.Bound.{u} (Region.mk (3/2) (8/5) (6/5) (46/25)) 25 6 := by
  apply Region.splitD (8/5)
  · apply Region.splitD (7/5)
    · exact Region.regular ⟨.contact 98 112, .zero, .square 156 45, .contact 221 106⟩ (by decide +kernel)
    · apply Region.splitD (3/2)
      · exact Region.regular ⟨.contact 73 92, .zero, .square 163 49, .contact 159 95⟩ (by decide +kernel)
      · apply Region.splitM (31/20)
        · apply Region.splitD (31/20)
          · exact Region.skew (89/100) ⟨.contact 64 85, .zero, .square 156 46, .contact 55 83⟩ (by decide +kernel)
          · apply Region.diagonal (151821/190000)
            · norm_num
            · norm_num [CornerTest, branchParameters]
        · apply Region.splitD (31/20)
          · exact Region.skew (4/5) ⟨.contact 55 72, .zero, .square 163 50, .contact 62 74⟩ (by decide +kernel)
          · exact Region.skew (69/100) ⟨.contact 44 59, .zero, .square 151 43, .contact 39 63⟩ (by decide +kernel)
  · apply Region.diagonal (151821/190000)
    · norm_num
    · norm_num [CornerTest, branchParameters]

private theorem region6 : Region.Bound.{u} (Region.mk 0 (3/4) (17/10) (189/100)) 29 6 := by
  exact Region.regular ⟨.contact 164 172, .zero, .contact 1125 180, .zero⟩ (by decide +kernel)

private theorem region7 : Region.Bound.{u} (Region.mk (3/4) 1 (13/8) (189/100)) 29 6 := by
  exact Region.regular ⟨.contact 135 171, .zero, .square 200 65, .contact 154 781⟩ (by decide +kernel)

private theorem region8 : Region.Bound.{u} (Region.mk 1 (5/4) (59/40) (189/100)) 29 6 := by
  exact Region.regular ⟨.contact 112 153, .zero, .square 171 51, .contact 99 157⟩ (by decide +kernel)

private theorem region9 : Region.Bound.{u} (Region.mk (5/4) (3/2) (13/10) (189/100)) 29 6 := by
  exact Region.regular ⟨.contact 157 137, .zero, .square 149 42, .contact 44 158⟩ (by decide +kernel)

private theorem region10 : Region.Bound.{u} (Region.mk (3/2) (8/5) (6/5) (189/100)) 29 6 := by
  apply Region.splitD (8/5)
  · exact Region.regular ⟨.contact 105 124, .zero, .square 142 37, .contact 86 126⟩ (by decide +kernel)
  · apply Region.diagonal (448609/690000)
    · norm_num
    · norm_num [CornerTest, branchParameters]

private theorem region11 : Region.Bound.{u} (Region.mk 0 (3/4) (17/10) (46/25)) 29 7 := by
  exact Region.regular ⟨.contact 191 163, .zero, .contact 1191 173, .zero⟩ (by decide +kernel)

private theorem region12 : Region.Bound.{u} (Region.mk (3/4) 1 (13/8) (46/25)) 29 7 := by
  exact Region.regular ⟨.contact 133 165, .zero, .square 222 78, .contact 146 389⟩ (by decide +kernel)

private theorem region13 : Region.Bound.{u} (Region.mk 1 (5/4) (59/40) (46/25)) 29 7 := by
  exact Region.regular ⟨.contact 138 143, .zero, .square 179 57, .contact 82 110⟩ (by decide +kernel)

private theorem region14 : Region.Bound.{u} (Region.mk (5/4) (3/2) (13/10) (46/25)) 29 7 := by
  apply Region.splitD (3/2)
  · exact Region.regular ⟨.contact 100 128, .zero, .square 160 46, .contact 99 135⟩ (by decide +kernel)
  · apply Region.diagonal (88949/110000)
    · norm_num
    · norm_num [CornerTest, branchParameters]

private theorem region15 : Region.Bound.{u} (Region.mk (3/2) (8/5) (6/5) (46/25)) 29 7 := by
  apply Region.splitD (8/5)
  · apply Region.splitD (7/5)
    · exact Region.regular ⟨.contact 98 113, .zero, .square 151 41, .contact 161 107⟩ (by decide +kernel)
    · apply Region.splitD (3/2)
      · exact Region.regular ⟨.contact 73 92, .zero, .square 159 47, .contact 117 95⟩ (by decide +kernel)
      · apply Region.splitM (31/20)
        · apply Region.splitD (31/20)
          · exact Region.skew (89/100) ⟨.contact 64 85, .zero, .square 163 49, .contact 55 82⟩ (by decide +kernel)
          · apply Region.diagonal (88949/110000)
            · norm_num
            · norm_num [CornerTest, branchParameters]
        · apply Region.splitD (31/20)
          · exact Region.skew (4/5) ⟨.contact 56 72, .zero, .square 150 42, .contact 55 76⟩ (by decide +kernel)
          · exact Region.skew (7/10) ⟨.contact 45 60, .zero, .square 148 42, .contact 39 61⟩ (by decide +kernel)
  · apply Region.diagonal (88949/110000)
    · norm_num
    · norm_num [CornerTest, branchParameters]

private theorem region16 : Region.Bound.{u} (Region.mk 0 (3/4) (17/10) (46/25)) 30 7 := by
  exact Region.regular ⟨.contact 180 165, .zero, .contact 1146 176, .zero⟩ (by decide +kernel)

def batch1 : List Inventory.Row :=
  [⟨.fixed 25 6, 0, 750, 1700, 1840⟩,
   ⟨.fixed 25 6, 750, 1000, 1625, 1840⟩,
   ⟨.fixed 25 6, 1000, 1250, 1475, 1840⟩,
   ⟨.fixed 25 6, 1250, 1500, 1300, 1840⟩,
   ⟨.fixed 25 6, 1500, 1600, 1200, 1840⟩,
   ⟨.fixed 29 6, 0, 750, 1700, 1890⟩,
   ⟨.fixed 29 6, 750, 1000, 1625, 1890⟩,
   ⟨.fixed 29 6, 1000, 1250, 1475, 1890⟩,
   ⟨.fixed 29 6, 1250, 1500, 1300, 1890⟩,
   ⟨.fixed 29 6, 1500, 1600, 1200, 1890⟩,
   ⟨.fixed 29 7, 0, 750, 1700, 1840⟩,
   ⟨.fixed 29 7, 750, 1000, 1625, 1840⟩,
   ⟨.fixed 29 7, 1000, 1250, 1475, 1840⟩,
   ⟨.fixed 29 7, 1250, 1500, 1300, 1840⟩,
   ⟨.fixed 29 7, 1500, 1600, 1200, 1840⟩,
   ⟨.fixed 30 7, 0, 750, 1700, 1840⟩]

theorem bound_batch1 {r : Inventory.Row} (hr : r ∈ batch1) {α : Type u} [DecidableEq α]
    {n k : ℕ} (P : Population α n k) (hs : r.scope.applies n k) (h : r.contains P.M P.D) :
    (k:ℝ)/n ≤ P.F := by
  simp only [batch1, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact region_inventory ⟨.fixed 25 6, 0, 750, 1700, 1840⟩ ⟨0, (3/4), (17/10), (46/25)⟩ rfl (by decide) (by decide +kernel) (@region1) P hs h
  · exact region_inventory ⟨.fixed 25 6, 750, 1000, 1625, 1840⟩ ⟨(3/4), 1, (13/8), (46/25)⟩ rfl (by decide) (by decide +kernel) (@region2) P hs h
  · exact region_inventory ⟨.fixed 25 6, 1000, 1250, 1475, 1840⟩ ⟨1, (5/4), (59/40), (46/25)⟩ rfl (by decide) (by decide +kernel) (@region3) P hs h
  · exact region_inventory ⟨.fixed 25 6, 1250, 1500, 1300, 1840⟩ ⟨(5/4), (3/2), (13/10), (46/25)⟩ rfl (by decide) (by decide +kernel) (@region4) P hs h
  · exact region_inventory ⟨.fixed 25 6, 1500, 1600, 1200, 1840⟩ ⟨(3/2), (8/5), (6/5), (46/25)⟩ rfl (by decide) (by decide +kernel) (@region5) P hs h
  · exact region_inventory ⟨.fixed 29 6, 0, 750, 1700, 1890⟩ ⟨0, (3/4), (17/10), (189/100)⟩ rfl (by decide) (by decide +kernel) (@region6) P hs h
  · exact region_inventory ⟨.fixed 29 6, 750, 1000, 1625, 1890⟩ ⟨(3/4), 1, (13/8), (189/100)⟩ rfl (by decide) (by decide +kernel) (@region7) P hs h
  · exact region_inventory ⟨.fixed 29 6, 1000, 1250, 1475, 1890⟩ ⟨1, (5/4), (59/40), (189/100)⟩ rfl (by decide) (by decide +kernel) (@region8) P hs h
  · exact region_inventory ⟨.fixed 29 6, 1250, 1500, 1300, 1890⟩ ⟨(5/4), (3/2), (13/10), (189/100)⟩ rfl (by decide) (by decide +kernel) (@region9) P hs h
  · exact region_inventory ⟨.fixed 29 6, 1500, 1600, 1200, 1890⟩ ⟨(3/2), (8/5), (6/5), (189/100)⟩ rfl (by decide) (by decide +kernel) (@region10) P hs h
  · exact region_inventory ⟨.fixed 29 7, 0, 750, 1700, 1840⟩ ⟨0, (3/4), (17/10), (46/25)⟩ rfl (by decide) (by decide +kernel) (@region11) P hs h
  · exact region_inventory ⟨.fixed 29 7, 750, 1000, 1625, 1840⟩ ⟨(3/4), 1, (13/8), (46/25)⟩ rfl (by decide) (by decide +kernel) (@region12) P hs h
  · exact region_inventory ⟨.fixed 29 7, 1000, 1250, 1475, 1840⟩ ⟨1, (5/4), (59/40), (46/25)⟩ rfl (by decide) (by decide +kernel) (@region13) P hs h
  · exact region_inventory ⟨.fixed 29 7, 1250, 1500, 1300, 1840⟩ ⟨(5/4), (3/2), (13/10), (46/25)⟩ rfl (by decide) (by decide +kernel) (@region14) P hs h
  · exact region_inventory ⟨.fixed 29 7, 1500, 1600, 1200, 1840⟩ ⟨(3/2), (8/5), (6/5), (46/25)⟩ rfl (by decide) (by decide +kernel) (@region15) P hs h
  · exact region_inventory ⟨.fixed 30 7, 0, 750, 1700, 1840⟩ ⟨0, (3/4), (17/10), (46/25)⟩ rfl (by decide) (by decide +kernel) (@region16) P hs h

end MMSFormal.TwoMark.Fixed
