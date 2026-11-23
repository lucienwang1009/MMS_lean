import MMSFormal.PartC_ExactVerification.BandMoments.BandTwelvePacked

namespace MMSFormal.MomentTwelve.Band
open Bernstein

def sortedIndices : List (Quad (Fin 11)) :=
  let ids := List.finRange 11
  ids.flatMap fun a => ids.flatMap fun b => if b<a then [] else
    ids.flatMap fun c => if c<b then [] else ids.filterMap fun d =>
      if d<c then none else some (a,b,c,d)

def fromQuad (a : Quad (Fin 11)) : DrawIndex := ![a.1,a.2.1,a.2.2.1,a.2.2.2]

private theorem sorted_mem (a b c d : Fin 11) (ab : a≤b) (bc : b≤c) (cd : c≤d) :
    (a,b,c,d) ∈ sortedIndices := by
  refine List.mem_flatMap.mpr ⟨a,List.mem_finRange a,List.mem_flatMap.mpr ⟨b,List.mem_finRange b,?_⟩⟩
  simp only [if_neg (not_lt.mpr ab)]
  refine List.mem_flatMap.mpr ⟨c,List.mem_finRange c,?_⟩
  simp only [if_neg (not_lt.mpr bc)]
  exact List.mem_filterMap.mpr ⟨d,List.mem_finRange d,by simp [not_lt.mpr cd]⟩

theorem packed_groups {p : Packed} (h : sortedIndices.all (fun v => p.check (fromQuad v)) = true) :
    ∀ a, p.group a = true := by
  intro a
  apply List.all_eq_true.mpr
  intro b _
  by_cases ba : b<a
  · simp [ba]
  · apply Bool.or_eq_true_iff.mpr <| Or.inr ?_
    apply List.all_eq_true.mpr
    intro c _
    by_cases cb : c<b
    · simp [cb]
    · apply Bool.or_eq_true_iff.mpr <| Or.inr ?_
      apply List.all_eq_true.mpr
      intro d _
      by_cases dc : d<c
      · simp [dc]
      · apply Bool.or_eq_true_iff.mpr <| Or.inr ?_
        exact List.all_eq_true.mp h (a,b,c,d) (sorted_mem a b c d (le_of_not_gt ba) (le_of_not_gt cb) (le_of_not_gt dc))

def Packed.block (p : Packed) (i : Fin 63) : Bool :=
  ((sortedIndices.drop (16*i.val)).take 16).all (fun v => p.check (fromQuad v))

theorem by_blocks (p : Packed) (hb : ∀ i, p.block i = true) :
    ∀ a, p.group a = true := by
  apply packed_groups
  apply List.all_eq_true.mpr
  intro v hv
  obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp hv
  have length_eq : sortedIndices.length=1001 := by decide +kernel
  have ihi : j/16 < 63 := by omega
  specialize hb ⟨j/16,ihi⟩
  apply List.all_eq_true.mp hb
  rw [←he]
  let l := sortedIndices.drop (16*(j/16))
  have hj' : j%16 < l.length := by simp [l]; omega
  have hk : j%16 < (l.take 16).length := by simp; omega
  apply List.mem_iff_getElem.mpr
  refine ⟨j%16,hk,?_⟩
  rw [List.getElem_take,List.getElem_drop]
  congr 1
  change 16*(j/16)+j%16=j
  omega

end MMSFormal.MomentTwelve.Band
