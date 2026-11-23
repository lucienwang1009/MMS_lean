import MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkPlan
import MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkBlossom
import MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkMinorant
import MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkFast
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Dedup

namespace MMSFormal.OneMark.Continuous

def Row.params (r : Row) : Params := ⟨r.pLo,r.pHi,0,r.uHi,r.lo,r.hi⟩

def leafDraw (b : Box) (i j : Fin 7) :=
  drawControl (b .leftDraw).1 (b .leftDraw).2 (b .rightDraw).1 (b .rightDraw).2 i j

/-- All degree-(6,6) draw controls on every leaf. Equal integer vectors only
need a single test against the parameter polynomial on the common box. -/
def weightsFor (r : Row) (t : Split) : List (List ℤ) :=
  ((t.leaves r.box).flatMap fun b => (List.finRange 7).flatMap fun i =>
    (List.finRange 7).map fun j => integerWeights r r.params (leafDraw b i j)).dedup

def checkRow (r : Row) (t : Split) : Bool :=
  let prepared := fastPrepare r r.params
  (weightsFor r t).all (Linear.check prepared)

theorem checked_nonneg (r : Row) (hr : r ∈ rows) (t : Split) (pass : checkRow r t = true)
    (p u y z w : ℝ) (h : InBox r.box (coordinates p u y z w)) :
    0 ≤ cleared r.polys (10^10) p u y z w := by
  obtain ⟨b,hb,hx⟩ := t.cover h
  apply cleared_nonneg_of_controls r.polys (10^10) p u y z w
    (b .leftDraw).1 (b .leftDraw).2 (b .rightDraw).1 (b .rightDraw).2
    (degree_of_mem r hr) (hx .leftDraw) (hx .rightDraw)
  intro i j
  apply fast_nonneg r r.params (leafDraw b i j) _ (h .p) (h .u) (h .mark)
  apply List.all_eq_true.mp pass
  unfold weightsFor
  apply List.mem_dedup.mpr
  exact List.mem_flatMap.mpr ⟨b,hb,List.mem_flatMap.mpr ⟨i,List.mem_finRange i,
    List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩⟩⟩

end MMSFormal.OneMark.Continuous
