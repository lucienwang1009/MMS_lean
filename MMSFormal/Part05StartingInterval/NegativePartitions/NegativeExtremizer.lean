import MMSFormal.Part05StartingInterval.NegativePartitions.NegativeLayers

namespace MMSFormal.Edition24
open Finset MMS MMS.Sampling

variable {α : Type*} [DecidableEq α]

/-- Every sample avoiding all negative coordinates wins. -/
theorem avoid_negatives (s A : Finset α) (hA : A ⊆ s) (k : ℕ) (x : α → ℝ)
    (nonneg : ∀ i ∈ s \ A, 0 ≤ x i) :
    (s.card-A.card).choose k ≤ (good s k x).card := by
  rw [←card_sdiff_of_subset hA,←card_powersetCard]
  apply card_le_card
  intro I hi
  obtain ⟨hI,hk⟩ := mem_powersetCard.mp hi
  exact mem_good.mpr ⟨⟨hI.trans sdiff_subset,hk⟩,sum_nonneg (fun i hi => nonneg i (hI hi))⟩

/-- Equality example on 3k+1 labels. Exactly the samples avoiding the three
negative coordinates win, so the binomial lower bound is sharp. -/
theorem three_negative_example (s A : Finset α) (hA : A ⊆ s) (ha : A.card = 3)
    {k : ℕ} (hk : 2 ≤ k) (hs : s.card = 3*k+1) :
    ∃ x : α → ℝ, (∑ i ∈ s, x i) = 0 ∧
      (good s k x).card = (3*k-2).choose k := by
  classical
  let x : α → ℝ := fun i => if i ∈ A then 2-3*(k:ℝ) else 3
  have eval (I : Finset α) : ∑ i ∈ I, x i = 3*I.card - (3*(k:ℝ)+1)*(I ∩ A).card := by
    calc
      _ = ∑ i ∈ I, (3 - (if i ∈ A then 3*(k:ℝ)+1 else 0)) := by
        apply sum_congr rfl
        intro i _
        by_cases hi : i ∈ A <;> simp [x,hi] <;> ring
      _ = _ := by
        rw [sum_sub_distrib,←sum_filter]
        have heq : I.filter (· ∈ A) = I ∩ A := by ext; simp
        simp [heq]; ring
  refine ⟨x,?_,?_⟩
  · rw [eval,inter_eq_right.mpr hA,ha,hs]
    push_cast; ring
  have G : good s k x = (s \ A).powersetCard k := by
    ext I
    rw [mem_good,mem_powersetCard]
    constructor
    · rintro ⟨⟨hi,hc⟩,hwin⟩
      refine ⟨?_,hc⟩
      intro i hI
      refine mem_sdiff.mpr ⟨hi hI,?_⟩
      intro ha'
      have pos : (1:ℝ) ≤ (I ∩ A).card := by
        exact_mod_cast card_pos.mpr (show (I ∩ A).Nonempty from ⟨i,mem_inter.mpr ⟨hI,ha'⟩⟩)
      rw [eval,hc] at hwin
      have hcoef : 0 ≤ 3*(k:ℝ)+1 := by positivity
      have := mul_le_mul_of_nonneg_left pos hcoef
      linarith
    · rintro ⟨hi,hc⟩
      refine ⟨⟨hi.trans sdiff_subset,hc⟩,sum_nonneg fun i hI => ?_⟩
      simp [x,(mem_sdiff.mp (hi hI)).2]
  rw [G,card_powersetCard,card_sdiff_of_subset hA,ha,hs]
  congr 1

end MMSFormal.Edition24
