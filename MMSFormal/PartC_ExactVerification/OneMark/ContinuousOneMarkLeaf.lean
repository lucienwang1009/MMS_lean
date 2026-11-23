import MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkReplay

namespace MMSFormal.OneMark.Continuous

/-- Check any set of first-draw controls, together with every second-draw
control on the leaf. Equal coefficient vectors require a single integer test. -/
def leafWeights (r : Row) (b : Box) (is : List (Fin 7)) : List (List ℤ) :=
  (is.flatMap (fun i => (List.finRange 7).map (fun j => integerWeights r r.params (leafDraw b i j)))).dedup

def checkLeafA (r : Row) (b : Box) (is : List (Fin 7)) : Bool :=
  let prepared := fastPrepare r r.params
  (leafWeights r b is).all (Linear.check prepared)

def checkLeaf (r : Row) (b : Box) := checkLeafA r b (List.finRange 7)

theorem checkLeaf_iff (r : Row) (b : Box) (is : List (Fin 7)) :
    checkLeafA r b is = true ↔ ∀ i ∈ is, ∀ j,
      Linear.check (fastPrepare r r.params) (integerWeights r r.params (leafDraw b i j)) = true := by
  constructor
  · intro ok i hi j
    apply List.all_eq_true.mp ok
    apply List.mem_dedup.mpr
    exact List.mem_flatMap.mpr ⟨i,hi,List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩⟩
  · intro h
    apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hx)
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    exact h i hi j

theorem checkLeaf_of_groups (r : Row) (b : Box) (gs : List (List (Fin 7)))
    (cover : ∀ i : Fin 7, ∃ g ∈ gs, i ∈ g)
    (checks : ∀ g ∈ gs, checkLeafA r b g = true) : checkLeaf r b = true := by
  apply (checkLeaf_iff _ _ _).mpr
  intro i _ j
  obtain ⟨g,hg,hi⟩ := cover i
  exact (checkLeaf_iff _ _ _).mp (checks g hg) i hi j

theorem checkRow_of_leaves (r : Row) (t : Split)
    (passes : ∀ b ∈ t.leaves r.box, checkLeaf r b = true) : checkRow r t = true := by
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨b,hb,mem⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hx)
  obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
  exact (checkLeaf_iff r b _).mp (passes b hb) i hi j

theorem checked_nonneg_of_leafs (r : Row) (hr : r ∈ rows) (t : Split)
    (passes : ∀ b ∈ t.leaves r.box, checkLeaf r b = true)
    (p u y z w : ℝ) (h : InBox r.box (coordinates p u y z w)) :
    0 ≤ cleared r.polys (10^10) p u y z w :=
  checked_nonneg r hr t (checkRow_of_leaves r t passes) p u y z w h

end MMSFormal.OneMark.Continuous
