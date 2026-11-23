import MMSFormal.Part05StartingInterval.NegativePartitions.NegativePartitions

namespace MMSFormal.Edition24
open Finset MMS MMS.Sampling

private theorem count_average {ι : Type*} (s : Finset ι) (k : ℕ) (f : Finset ι → ℝ) :
    (s.card.choose k:ℝ) * average s k f = ∑ I ∈ s.powersetCard k, f I := by
  unfold average
  by_cases h : k ≤ s.card
  · have hc : (s.card.choose k:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
    field_simp
  · simp [powersetCard_eq_empty.mpr (by omega : s.card < k)]

/-- Exact disintegration on a sign class. The identity includes empty layers,
where the probability mass vanishes. -/
theorem sign_mixture {M N : Type*} [Fintype M] [Fintype N] [DecidableEq M] [DecidableEq N]
    (x : M → ℝ) (y : N → ℝ) (k : ℕ) :
    success univ k (Sum.elim x y) =
      ∑ j ∈ range (k+1), layerMass (Fintype.card M + Fintype.card N) (Fintype.card M) k j *
        signRate x y j (k-j) := by
  classical
  let S := (univ : Finset (M ⊕ N)).powersetCard k
  let win := fun I : Finset (M ⊕ N) => if 0 ≤ ∑ i ∈ I, Sum.elim x y i then (1:ℝ) else 0
  have fiber (j : ℕ) (hj : j ≤ k) :
      (∑ I ∈ S.filter (fun I => I.toLeft.card = j), win I) =
        ((Fintype.card M).choose j:ℝ) * ((Fintype.card N).choose (k-j):ℝ) * signRate x y j (k-j) := by
    let X := (univ : Finset M).powersetCard j
    let Y := (univ : Finset N).powersetCard (k-j)
    let f (p : Finset M × Finset N) := win (p.1.disjSum p.2)
    have pairs : (∑ I ∈ S.filter (fun I => I.toLeft.card = j), win I) = ∑ p ∈ X ×ˢ Y, f p := by
      apply sum_nbij' (fun I => (I.toLeft,I.toRight)) (fun p => p.1.disjSum p.2)
      · intro I hi
        obtain ⟨hi,hj'⟩ := mem_filter.mp hi
        have hI := (mem_powersetCard.mp hi).2
        have h := card_toLeft_add_card_toRight (u:=I)
        exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hj'⟩,
          mem_powersetCard.mpr ⟨subset_univ _,by change I.toRight.card = k-j; omega⟩⟩
      · intro p hp
        obtain ⟨h₁,h₂⟩ := mem_product.mp hp
        have hI := (mem_powersetCard.mp h₁).2
        have hJ := (mem_powersetCard.mp h₂).2
        apply mem_filter.mpr
        refine ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,by simpa using hI⟩
        rw [card_disjSum,hI,hJ]; omega
      · intro I _; exact toLeft_disjSum_toRight
      · intro p _; simp
      · intro I _; simp [f,toLeft_disjSum_toRight]
    rw [pairs,sum_product]
    unfold signRate
    let g (A : Finset M) (B : Finset N) : ℝ := if 0 ≤ (∑ a ∈ A,x a) + ∑ b ∈ B,y b then 1 else 0
    have counted (A : Finset M) :
        ((Fintype.card N).choose (k-j):ℝ) * average univ (k-j) (g A) = ∑ B ∈ Y, g A B := by
      simpa only [card_univ] using count_average (univ : Finset N) (k-j) (g A)
    rw [mul_right_comm]
    rw [←card_univ (α:=M),count_average, sum_mul]
    apply sum_congr rfl
    intro A _
    rw [mul_comm]
    apply Eq.trans _ (counted A).symm
    apply sum_congr rfl
    intro B _; simp [f,g,win,sum_disjSum]
  have disjoint : ∑ I ∈ S, win I = ∑ j ∈ range (k+1), ∑ I ∈ S.filter (fun I => I.toLeft.card=j), win I := by
    symm
    apply sum_fiberwise_of_maps_to
    intro I hi
    have h := card_toLeft_le (u:=I)
    have hk := (mem_powersetCard.mp hi).2
    apply mem_range.mpr
    omega
  rw [success_eq_average,average]
  change (∑ I ∈ S, win I)/_ = _
  rw [disjoint,sum_div]
  apply sum_congr rfl
  intro j hj
  have hj' : j ≤ k := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [fiber j hj',layerMass,layerWays,if_pos hj']
  simp only [Nat.add_sub_cancel_left,Nat.cast_mul,card_univ,Fintype.card_sum]
  ring

end MMSFormal.Edition24
