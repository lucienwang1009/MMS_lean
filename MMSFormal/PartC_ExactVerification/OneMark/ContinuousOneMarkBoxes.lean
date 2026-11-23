import MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkData
import Mathlib.Data.List.Basic

namespace MMSFormal.OneMark.Continuous
inductive Axis | p | u | mark | leftDraw | rightDraw
  deriving DecidableEq
abbrev Box := Axis → ℚ × ℚ

def Row.box (r : Row) : Box
  | .p => (r.pLo,r.pHi)
  | .u => (0,r.uHi)
  | .mark => (r.lo,r.hi)
  | .leftDraw | .rightDraw => (r.bgLo,r.bgHi)

def coordinates (p u y z w : ℝ) : Axis → ℝ
  | .p => p | .u => u | .mark => y | .leftDraw => z | .rightDraw => w

def InBox (b : Box) (x : Axis → ℝ) : Prop :=
  ∀ a, ((b a).1:ℝ) ≤ x a ∧ x a ≤ ((b a).2:ℝ)

def halfBox (b : Box) (a : Axis) (right : Bool) : Box :=
  let mid := ((b a).1 + (b a).2)/2
  Function.update b a (if right then (mid,(b a).2) else ((b a).1,mid))

inductive Split | leaf | node (a : Axis) (left right : Split)

def Split.leaves : Split → Box → List Box
  | .leaf, b => [b]
  | .node a l r, b => l.leaves (halfBox b a false) ++ r.leaves (halfBox b a true)

private theorem half_cover {b : Box} {x : Axis → ℝ} (h : InBox b x) (a : Axis) :
    InBox (halfBox b a false) x ∨ InBox (halfBox b a true) x := by
  let mid : ℚ := ((b a).1+(b a).2)/2
  rcases le_total (x a) (mid:ℝ) with left | right
  · left
    intro i
    by_cases same : i = a
    · subst i; simpa only [halfBox,Function.update_self,Bool.false_eq_true,if_false] using And.intro (h a).1 left
    · simpa only [halfBox,Function.update_of_ne same] using h i
  · right
    intro i
    by_cases same : i = a
    · subst i; simpa only [halfBox,Function.update_self,if_true] using And.intro right (h a).2
    · simpa only [halfBox,Function.update_of_ne same] using h i

theorem Split.cover (t : Split) {b : Box} {x : Axis → ℝ} (h : InBox b x) :
    ∃ leaf ∈ t.leaves b, InBox leaf x := by
  induction t generalizing b with
  | leaf => exact ⟨b, by simp [Split.leaves],h⟩
  | node a l r ihl ihr =>
    rcases half_cover h a with left | right
    · obtain ⟨leaf,mem,inside⟩ := ihl left
      exact ⟨leaf,List.mem_append_left _ mem,inside⟩
    · obtain ⟨leaf,mem,inside⟩ := ihr right
      exact ⟨leaf,List.mem_append_right _ mem,inside⟩

end MMSFormal.OneMark.Continuous
