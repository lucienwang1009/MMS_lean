import MMSFormal.Part05StartingInterval.NegativePartitions.NegativeMixture

namespace MMSFormal.Edition24
open Finset MMS MMS.Sampling

/-- Transport a bound on the two sign classes, with individually indexed labels,
back to the original finite population. -/
theorem split_population {α : Type*} [DecidableEq α] (s A : Finset α) (hA : A ⊆ s)
    {h u k : ℕ} (ha : A.card = h) (hu : (s \ A).card = u)
    (z : α → ℝ) (L : ℝ) (total : 0 ≤ ∑ i ∈ s, z i) (negative : ∀ i ∈ A, z i ≤ 0)
    (exhaust : Prop) (unmarked : exhaust → ∀ i ∈ s \ A, 0 ≤ z i)
    (H : ∀ x : Fin h → ℝ, ∀ y : Fin u → ℝ,
      0 ≤ (∑ i, x i) + ∑ i, y i → (∀ i, x i ≤ 0) → (exhaust → ∀ i, 0 ≤ y i) →
        L ≤ success univ k (Sum.elim x y)) :
    L ≤ success s k z := by
  classical
  let a := (A.equivFinOfCardEq ha).symm
  let b := ((s \ A).equivFinOfCardEq hu).symm
  let f : Fin h ⊕ Fin u → α := Sum.elim (fun i => (a i).val) (fun j => (b j).val)
  let e : (Fin h ⊕ Fin u) ↪ α := ⟨f, by
    intro l r eq
    cases l with
    | inl i =>
      cases r with
      | inl j => exact congrArg Sum.inl (a.injective (Subtype.ext eq))
      | inr j =>
        have h1 := (a i).property
        have h2 := (mem_sdiff.mp (b j).property).2
        change (a i).val = (b j).val at eq
        exact (h2 (eq ▸ h1)).elim
    | inr i =>
      cases r with
      | inl j =>
        have h1 := (a j).property
        have h2 := (mem_sdiff.mp (b i).property).2
        change (b i).val = (a j).val at eq
        exact (h2 (eq.symm ▸ h1)).elim
      | inr j => exact congrArg Sum.inr (b.injective (Subtype.ext eq))⟩
  have rng : univ.map e = s := by
    ext v
    constructor
    · intro hv
      obtain ⟨i,-,rfl⟩ := mem_map.mp hv
      cases i with
      | inl i => exact hA (a i).property
      | inr j => exact (mem_sdiff.mp (b j).property).1
    · intro hv
      by_cases vA : v ∈ A
      · obtain ⟨i,hi⟩ := a.surjective ⟨v,vA⟩
        exact mem_map.mpr ⟨Sum.inl i,mem_univ _,congrArg Subtype.val hi⟩
      · obtain ⟨i,hi⟩ := b.surjective ⟨v,mem_sdiff.mpr ⟨hv,vA⟩⟩
        exact mem_map.mpr ⟨Sum.inr i,mem_univ _,congrArg Subtype.val hi⟩
  let x := fun i => z (a i).val
  let y := fun i => z (b i).val
  have val : Sum.elim x y = fun i => z (e i) := by funext i; cases i <;> rfl
  have tot : 0 ≤ (∑ i, x i) + ∑ i, y i := by
    have h : 0 ≤ ∑ i, z (e i) := by rw [←sum_map,rng]; exact total
    simpa only [←val,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr] using h
  have rate := H x y tot (fun i => negative _ (a i).property)
    (fun h i => unmarked h _ (b i).property)
  rw [val,success_eq_average,average] at rate
  rw [success_eq_average,average,←rng,powersetCard_map,sum_map]
  simpa only [RelEmbedding.coe_toEmbedding,mapEmbedding_apply,sum_map,card_map] using rate

end MMSFormal.Edition24
