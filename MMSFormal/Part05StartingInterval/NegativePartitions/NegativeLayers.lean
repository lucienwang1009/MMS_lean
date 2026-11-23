import MMSFormal.Part03Sampling.FiniteSampling

/-! Hypergeometric layers of a labelled sample and deletion of a marked negative entry. -/
namespace MMSFormal.Edition24
open Finset MMS MMS.Sampling

variable {α : Type*} [DecidableEq α]

/-- Number of samples with `j` marked labels, also for an empty layer. -/
def layerWays (m a k j : ℕ) : ℕ :=
  if j ≤ k then a.choose j * (m-a).choose (k-j) else 0

def layer (s A : Finset α) (k j : ℕ) : Finset (Finset α) :=
  (s.powersetCard k).filter (fun I => (I ∩ A).card = j)

theorem card_layer (s A : Finset α) (hA : A ⊆ s) (k j : ℕ) :
    (layer s A k j).card = layerWays s.card A.card k j := by
  classical
  by_cases h : j ≤ k
  · rw [layerWays,if_pos h,←card_sdiff_of_subset hA,←card_powersetCard,←card_powersetCard,←card_product]
    apply card_nbij' (fun I => (I ∩ A,I \ A)) (fun p => p.1 ∪ p.2)
    · intro I hi
      obtain ⟨hI,hj⟩ := mem_filter.mp hi
      obtain ⟨hs,hk⟩ := mem_powersetCard.mp hI
      apply mem_product.mpr
      refine ⟨mem_powersetCard.mpr ⟨inter_subset_right,hj⟩,mem_powersetCard.mpr ⟨?_,?_⟩⟩
      · intro i hi
        exact mem_sdiff.mpr ⟨hs (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩
      · have eq : I \ A = I \ (I ∩ A) := by ext; simp
        change (I \ A).card = k-j
        rw [eq,card_sdiff_of_subset inter_subset_left,hj,hk]
    · intro p hp
      obtain ⟨ha,hc⟩ := mem_product.mp hp
      obtain ⟨ha,hj⟩ := mem_powersetCard.mp ha
      obtain ⟨hc,hr⟩ := mem_powersetCard.mp hc
      have dis : Disjoint p.1 p.2 := disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp (hc h₂)).2 (ha h₁)
      apply mem_filter.mpr
      refine ⟨mem_powersetCard.mpr ⟨union_subset (ha.trans hA) (hc.trans sdiff_subset),?_⟩,?_⟩
      · rw [card_union_of_disjoint dis,hj,hr]; omega
      · have eq : (p.1 ∪ p.2) ∩ A = p.1 := by
          ext i
          constructor
          · intro hi
            obtain ⟨hi,hA'⟩ := mem_inter.mp hi
            exact (mem_union.mp hi).elim id (fun h₂ => ((mem_sdiff.mp (hc h₂)).2 hA').elim)
          · intro hi
            exact mem_inter.mpr ⟨mem_union_left _ hi,ha hi⟩
        rw [eq,hj]
    · intro I _
      ext i
      simp only [mem_union,mem_inter,mem_sdiff]
      tauto
    · intro p hp
      obtain ⟨ha,hc⟩ := mem_product.mp hp
      have ha' := (mem_powersetCard.mp ha).1
      have hc' := (mem_powersetCard.mp hc).1
      apply Prod.ext <;> apply Finset.ext <;> intro i
      all_goals
        have h₁ := @ha' i
        have h₂ : i ∈ p.2 → i ∉ A := fun hi => (mem_sdiff.mp (hc' hi)).2
        simp only [mem_union,mem_inter,mem_sdiff]
        tauto
  · rw [layerWays,if_neg h,card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro I hi
    obtain ⟨hI,hj⟩ := mem_filter.mp hi
    have hk := (mem_powersetCard.mp hI).2
    have := card_le_card (inter_subset_left (s₂ := A) (s₁ := I))
    omega

private theorem erase_good (s : Finset α) (i : α) (k : ℕ) (x : α → ℝ) :
    good (s.erase i) k x = (good s k x).filter (i ∉ ·) := by
  classical
  ext I
  simp only [mem_good, mem_filter, subset_erase]
  tauto

theorem marked_deletion_identity (s A : Finset α) (k : ℕ) (x : α → ℝ) :
    (∑ i ∈ A, (good (s.erase i) k x).card) =
      ∑ I ∈ good s k x, (A \ I).card := by
  classical
  simp only [erase_good,Finset.card_filter]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro I _
  rw [show A \ I = A.filter (· ∉ I) by ext; simp]
  simp [Finset.card_filter]

private theorem sum_shortfall (s A : Finset α) (hA : A ⊆ s) (k b : ℕ) :
    (∑ I ∈ s.powersetCard k, (b - (I ∩ A).card)) =
      ∑ j ∈ range b, layerWays s.card A.card k j * (b-j) := by
  classical
  calc
    _ = ∑ I ∈ s.powersetCard k, ∑ j ∈ range b, if (I ∩ A).card = j then b-j else 0 := by
      apply sum_congr rfl
      intro I _
      by_cases h : (I ∩ A).card < b <;> simp [h, Nat.sub_eq_zero_of_le] <;> omega
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [←sum_filter]
      simp [←card_layer s A hA k j,layer]

theorem marked_deletion_count (s A : Finset α) (hA : A ⊆ s) (k b : ℕ) (hb : b ≤ A.card)
    (x : α → ℝ) :
    (∑ i ∈ A, (good (s.erase i) k x).card) ≤
      (A.card - b) * (good s k x).card +
      ∑ j ∈ range b, layerWays s.card A.card k j * (b-j) := by
  classical
  rw [marked_deletion_identity,←sum_shortfall s A hA]
  calc
    _ ≤ ∑ I ∈ good s k x, ((A.card-b) + (b-(I ∩ A).card)) := by
      apply sum_le_sum
      intro I _
      have hcard : (A \ I).card = A.card - (I ∩ A).card := by
        have eq : A \ I = A \ (I ∩ A) := by ext; simp [and_comm,and_imp]
        rw [eq,card_sdiff_of_subset inter_subset_right]
      rw [hcard]; omega
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul,Nat.mul_comm]
      apply Nat.add_le_add_left
      apply sum_le_sum_of_subset
      exact filter_subset _ _


/-- The hypergeometric probability of the layer with exactly `j` marked labels. -/
noncomputable def layerMass (m a k j : ℕ) : ℝ :=
  (layerWays m a k j : ℝ) / m.choose k

/-- Deleting a uniformly chosen marked label and keeping the surviving samples yields
the lower bound in the random deletion lemma. The sign of the deleted label is only
needed to supply the bound on the resulting populations. -/
theorem marked_deletion (s A : Finset α) (hA : A ⊆ s) (k b : ℕ)
    (hk : k < s.card) (hb : b < A.card) (x : α → ℝ) (L : ℝ)
    (H : ∀ i ∈ A, L ≤ success (s.erase i) k x) :
    ((A.card:ℝ) * ((s.card:ℝ)-k) * L / s.card -
        ∑ j ∈ range b, ((b:ℝ) - j) * layerMass s.card A.card k j) /
        ((A.card:ℝ)-b) ≤ success s k x := by
  classical
  have hm : (0:ℝ) < s.card := by exact_mod_cast (show 0 < s.card by omega)
  have hden : (0:ℝ) < s.card.choose k := by exact_mod_cast Nat.choose_pos hk.le
  have hsub : (0:ℝ) < (s.card-1).choose k := by exact_mod_cast Nat.choose_pos (show k ≤ s.card-1 by omega)
  have hadd : s.card-1+1=s.card := by omega
  have ident := Nat.choose_mul_succ_eq (s.card-1) k
  rw [hadd] at ident
  have ident' : (((s.card-1).choose k:ℕ):ℝ) * s.card = (s.card.choose k:ℝ) * ((s.card:ℝ)-k) := by
    exact_mod_cast ((Nat.cast_sub hk.le : ((s.card-k:ℕ):ℝ) = _ ) ▸
      (show (((s.card-1).choose k:ℕ):ℝ) * s.card = (s.card.choose k:ℝ) * ((s.card-k:ℕ):ℝ) by exact_mod_cast ident))
  have hL : A.card * (L * ((s.card-1).choose k:ℝ)) ≤ ∑ i ∈ A, ((good (s.erase i) k x).card:ℝ) := by
    have h := sum_le_sum (s:=A) (f:=fun _ => L * ((s.card-1).choose k:ℝ))
      (g:=fun i => ((good (s.erase i) k x).card:ℝ)) (fun i hi => by
        have q := H i hi
        rw [success, card_erase_of_mem (hA hi)] at q
        exact (le_div_iff₀ hsub).mp q)
    simpa using h
  have hc : (∑ i ∈ A, ((good (s.erase i) k x).card:ℝ)) ≤
      ((A.card:ℝ)-b) * (good s k x).card +
      ∑ j ∈ range b, (layerWays s.card A.card k j:ℝ) * ((b-j:ℕ):ℝ) := by
    rw [←Nat.cast_sub hb.le]
    exact_mod_cast marked_deletion_count s A hA k b hb.le x
  have sums : (∑ j ∈ range b, ((b:ℝ)-j) * layerMass s.card A.card k j) * s.card.choose k =
      ∑ j ∈ range b, (layerWays s.card A.card k j:ℝ)*((b-j:ℕ):ℝ) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro j hj
    rw [Nat.cast_sub (mem_range.mp hj).le]
    unfold layerMass
    field_simp
  have hb' : (0:ℝ) < (A.card:ℝ)-b := by exact sub_pos.mpr (by exact_mod_cast hb)
  rw [div_le_iff₀ hb',success,div_mul_eq_mul_div,le_div_iff₀ hden,sub_mul,sums]
  rw [div_mul_eq_mul_div]
  have eq : (A.card:ℝ)*((s.card:ℝ)-k)*L*(s.card.choose k:ℝ)/s.card =
      A.card*(L*((s.card-1).choose k:ℝ)) := by
    apply (div_eq_iff hm.ne').mpr
    linear_combination -(A.card:ℝ)*L*ident'
  rw [eq]
  linarith only [hL.trans hc]

end MMSFormal.Edition24
