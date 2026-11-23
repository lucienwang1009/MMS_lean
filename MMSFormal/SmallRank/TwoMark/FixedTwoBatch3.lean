import MMSFormal.SmallRank.TwoMark.FixedTwoDomain

namespace MMSFormal.TwoMark.Fixed
open MMSFormal.Certificates.LargeRoot

set_option maxHeartbeats 0
set_option maxRecDepth 100000

universe u

private theorem region33 : Region.Bound.{u} (Region.mk 1 (5/4) (59/40) (189/100)) 33 7 := by
  exact Region.regular ⟨.contact 113 152, .zero, .square 170 51, .contact 97 147⟩ (by decide +kernel)

private theorem region34 : Region.Bound.{u} (Region.mk (5/4) (3/2) (13/10) (189/100)) 33 7 := by
  exact Region.regular ⟨.contact 168 138, .zero, .square 151 43, .contact 40 152⟩ (by decide +kernel)

private theorem region35 : Region.Bound.{u} (Region.mk (3/2) (8/5) (6/5) (189/100)) 33 7 := by
  apply Region.splitD (8/5)
  · exact Region.regular ⟨.contact 104 122, .zero, .square 139 35, .contact 72 120⟩ (by decide +kernel)
  · apply Region.diagonal (3527/5200)
    · norm_num
    · norm_num [CornerTest, branchParameters]

private theorem region36 : Region.Bound.{u} (Region.mk 0 (3/4) (17/10) (189/100)) 34 7 := by
  exact Region.regular ⟨.contact 164 173, .zero, .contact 1128 182, .zero⟩ (by decide +kernel)

private theorem region37 : Region.Bound.{u} (Region.mk (3/4) 1 (13/8) (189/100)) 34 7 := by
  exact Region.regular ⟨.contact 137 173, .zero, .square 196 63, .contact 158 997⟩ (by decide +kernel)

private theorem region38 : Region.Bound.{u} (Region.mk 1 (5/4) (59/40) (189/100)) 34 7 := by
  exact Region.regular ⟨.contact 115 155, .zero, .square 174 52, .contact 104 166⟩ (by decide +kernel)

private theorem region39 : Region.Bound.{u} (Region.mk (5/4) (3/2) (13/10) (189/100)) 34 7 := by
  exact Region.regular ⟨.contact 145 136, .zero, .square 141 37, .contact 45 148⟩ (by decide +kernel)

private theorem region40 : Region.Bound.{u} (Region.mk (3/2) (8/5) (6/5) (189/100)) 34 7 := by
  apply Region.splitD (8/5)
  · exact Region.regular ⟨.contact 107 127, .zero, .square 139 35, .contact 81 124⟩ (by decide +kernel)
  · apply Region.diagonal (29143/45000)
    · norm_num
    · norm_num [CornerTest, branchParameters]

private theorem region41 : Region.Bound.{u} (Region.mk 0 (3/4) (17/10) (46/25)) 21 5 := by
  exact Region.regular ⟨.contact 187 162, .zero, .contact 1194 170, .zero⟩ (by decide +kernel)

private theorem region42 : Region.Bound.{u} (Region.mk (3/4) 1 (13/8) (46/25)) 21 5 := by
  exact Region.regular ⟨.contact 125 162, .zero, .square 219 77, .contact 138 387⟩ (by decide +kernel)

private theorem region43 : Region.Bound.{u} (Region.mk 1 (5/4) (59/40) (46/25)) 21 5 := by
  exact Region.regular ⟨.contact 143 142, .zero, .square 180 58, .contact 80 107⟩ (by decide +kernel)

private theorem region44 : Region.Bound.{u} (Region.mk (5/4) (3/2) (13/10) (46/25)) 21 5 := by
  apply Region.splitD (3/2)
  · exact Region.regular ⟨.contact 99 127, .zero, .square 162 47, .contact 98 132⟩ (by decide +kernel)
  · apply Region.diagonal (7859/10000)
    · norm_num
    · norm_num [CornerTest, branchParameters]

private theorem region45 : Region.Bound.{u} (Region.mk (3/2) (8/5) (6/5) (46/25)) 21 5 := by
  apply Region.splitD (8/5)
  · apply Region.splitD (7/5)
    · exact Region.regular ⟨.contact 99 111, .zero, .square 153 43, .contact 345 103⟩ (by decide +kernel)
    · apply Region.splitD (3/2)
      · exact Region.regular ⟨.contact 73 91, .zero, .square 161 49, .contact 237 96⟩ (by decide +kernel)
      · apply Region.splitM (31/20)
        · apply Region.splitD (31/20)
          · exact Region.skew (22/25) ⟨.contact 63 84, .zero, .square 154 45, .contact 61 85⟩ (by decide +kernel)
          · apply Region.diagonal (7859/10000)
            · norm_num
            · norm_num [CornerTest, branchParameters]
        · apply Region.splitD (31/20)
          · exact Region.skew (79/100) ⟨.contact 55 71, .zero, .square 157 47, .contact 52 74⟩ (by decide +kernel)
          · exact Region.skew (17/25) ⟨.contact 43 58, .zero, .square 146 41, .contact 42 63⟩ (by decide +kernel)
  · apply Region.diagonal (7859/10000)
    · norm_num
    · norm_num [CornerTest, branchParameters]

private theorem region46 : Region.Bound.{u} (Region.mk 0 (3/4) (17/10) (46/25)) 22 5 := by
  exact Region.regular ⟨.contact 173 165, .zero, .contact 1139 173, .zero⟩ (by decide +kernel)

private theorem region47 : Region.Bound.{u} (Region.mk (3/4) 1 (13/8) (46/25)) 22 5 := by
  exact Region.regular ⟨.contact 134 165, .zero, .square 218 77, .contact 145 1087⟩ (by decide +kernel)

private theorem region48 : Region.Bound.{u} (Region.mk 1 (5/4) (59/40) (46/25)) 22 5 := by
  exact Region.regular ⟨.contact 117 144, .zero, .square 171 52, .contact 84 118⟩ (by decide +kernel)

def batch3 : List Inventory.Row :=
  [⟨.fixed 33 7, 1000, 1250, 1475, 1890⟩,
   ⟨.fixed 33 7, 1250, 1500, 1300, 1890⟩,
   ⟨.fixed 33 7, 1500, 1600, 1200, 1890⟩,
   ⟨.fixed 34 7, 0, 750, 1700, 1890⟩,
   ⟨.fixed 34 7, 750, 1000, 1625, 1890⟩,
   ⟨.fixed 34 7, 1000, 1250, 1475, 1890⟩,
   ⟨.fixed 34 7, 1250, 1500, 1300, 1890⟩,
   ⟨.fixed 34 7, 1500, 1600, 1200, 1890⟩,
   ⟨.fixed 21 5, 0, 750, 1700, 1840⟩,
   ⟨.fixed 21 5, 750, 1000, 1625, 1840⟩,
   ⟨.fixed 21 5, 1000, 1250, 1475, 1840⟩,
   ⟨.fixed 21 5, 1250, 1500, 1300, 1840⟩,
   ⟨.fixed 21 5, 1500, 1600, 1200, 1840⟩,
   ⟨.fixed 22 5, 0, 750, 1700, 1840⟩,
   ⟨.fixed 22 5, 750, 1000, 1625, 1840⟩,
   ⟨.fixed 22 5, 1000, 1250, 1475, 1840⟩]

theorem bound_batch3 {r : Inventory.Row} (hr : r ∈ batch3) {α : Type u} [DecidableEq α]
    {n k : ℕ} (P : Population α n k) (hs : r.scope.applies n k) (h : r.contains P.M P.D) :
    (k:ℝ)/n ≤ P.F := by
  simp only [batch3, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact region_inventory ⟨.fixed 33 7, 1000, 1250, 1475, 1890⟩ ⟨1, (5/4), (59/40), (189/100)⟩ rfl (by decide) (by decide +kernel) (@region33) P hs h
  · exact region_inventory ⟨.fixed 33 7, 1250, 1500, 1300, 1890⟩ ⟨(5/4), (3/2), (13/10), (189/100)⟩ rfl (by decide) (by decide +kernel) (@region34) P hs h
  · exact region_inventory ⟨.fixed 33 7, 1500, 1600, 1200, 1890⟩ ⟨(3/2), (8/5), (6/5), (189/100)⟩ rfl (by decide) (by decide +kernel) (@region35) P hs h
  · exact region_inventory ⟨.fixed 34 7, 0, 750, 1700, 1890⟩ ⟨0, (3/4), (17/10), (189/100)⟩ rfl (by decide) (by decide +kernel) (@region36) P hs h
  · exact region_inventory ⟨.fixed 34 7, 750, 1000, 1625, 1890⟩ ⟨(3/4), 1, (13/8), (189/100)⟩ rfl (by decide) (by decide +kernel) (@region37) P hs h
  · exact region_inventory ⟨.fixed 34 7, 1000, 1250, 1475, 1890⟩ ⟨1, (5/4), (59/40), (189/100)⟩ rfl (by decide) (by decide +kernel) (@region38) P hs h
  · exact region_inventory ⟨.fixed 34 7, 1250, 1500, 1300, 1890⟩ ⟨(5/4), (3/2), (13/10), (189/100)⟩ rfl (by decide) (by decide +kernel) (@region39) P hs h
  · exact region_inventory ⟨.fixed 34 7, 1500, 1600, 1200, 1890⟩ ⟨(3/2), (8/5), (6/5), (189/100)⟩ rfl (by decide) (by decide +kernel) (@region40) P hs h
  · exact region_inventory ⟨.fixed 21 5, 0, 750, 1700, 1840⟩ ⟨0, (3/4), (17/10), (46/25)⟩ rfl (by decide) (by decide +kernel) (@region41) P hs h
  · exact region_inventory ⟨.fixed 21 5, 750, 1000, 1625, 1840⟩ ⟨(3/4), 1, (13/8), (46/25)⟩ rfl (by decide) (by decide +kernel) (@region42) P hs h
  · exact region_inventory ⟨.fixed 21 5, 1000, 1250, 1475, 1840⟩ ⟨1, (5/4), (59/40), (46/25)⟩ rfl (by decide) (by decide +kernel) (@region43) P hs h
  · exact region_inventory ⟨.fixed 21 5, 1250, 1500, 1300, 1840⟩ ⟨(5/4), (3/2), (13/10), (46/25)⟩ rfl (by decide) (by decide +kernel) (@region44) P hs h
  · exact region_inventory ⟨.fixed 21 5, 1500, 1600, 1200, 1840⟩ ⟨(3/2), (8/5), (6/5), (46/25)⟩ rfl (by decide) (by decide +kernel) (@region45) P hs h
  · exact region_inventory ⟨.fixed 22 5, 0, 750, 1700, 1840⟩ ⟨0, (3/4), (17/10), (46/25)⟩ rfl (by decide) (by decide +kernel) (@region46) P hs h
  · exact region_inventory ⟨.fixed 22 5, 750, 1000, 1625, 1840⟩ ⟨(3/4), 1, (13/8), (46/25)⟩ rfl (by decide) (by decide +kernel) (@region47) P hs h
  · exact region_inventory ⟨.fixed 22 5, 1000, 1250, 1475, 1840⟩ ⟨1, (5/4), (59/40), (46/25)⟩ rfl (by decide) (by decide +kernel) (@region48) P hs h

end MMSFormal.TwoMark.Fixed
