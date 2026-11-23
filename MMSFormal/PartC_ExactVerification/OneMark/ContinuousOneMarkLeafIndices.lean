import MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkLeaf

namespace MMSFormal.OneMark.Continuous

theorem checkRow_of_indices (r : Row) (t : Split) (count : ℕ)
    (length_eq : (t.leaves r.box).length = count)
    (done : ∀ i : Fin count, checkLeaf r ((t.leaves r.box).getD i.val r.box) = true) :
    checkRow r t = true := by
  apply checkRow_of_leaves
  intro b hb
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hb
  have h := done ⟨i,length_eq ▸ hi⟩
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some] using h

end MMSFormal.OneMark.Continuous
