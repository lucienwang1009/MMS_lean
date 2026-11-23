import MMSFormal.Part05StartingInterval.DensityRanges.PopulationBase

/-! Coordinate slabs for the lower density band. -/

namespace MMSFormal.LowerBand

inductive Slab | first | second | third | fourth | fifth
  deriving DecidableEq

/-- Left end and right end in M, followed by the bottom D of the two-mark box. -/
noncomputable def Slab.edges : Slab → ℝ × ℝ × ℝ
  | .first  => (0,     3/4, 17/10)
  | .second => (3/4,   1,   13/8)
  | .third  => (1,     5/4, 59/40)
  | .fourth => (5/4,   3/2, 13/10)
  | .fifth  => (3/2,   8/5, 6/5)

def Slab.containsM (j : Slab) (M : ℝ) : Prop :=
  j.edges.1 ≤ M ∧ M ≤ j.edges.2.1

private theorem slab_cover {M : ℝ} (h0 : 0 ≤ M) (hM : M ≤ 8/5) :
    ∃ j : Slab, j.containsM M := by
  rcases le_total M (3/4) with h₁ | h₁
  · exact ⟨.first, h0, h₁⟩
  rcases le_total M 1 with h₂ | h₂
  · exact ⟨.second, h₁, h₂⟩
  rcases le_total M (5/4) with h₃ | h₃
  · exact ⟨.third, h₂, h₃⟩
  rcases le_total M (3/2) with h₄ | h₄
  · exact ⟨.fourth, h₃, h₄⟩
  exact ⟨.fifth, h₄, hM⟩

end MMSFormal.LowerBand
