import MMSFormal.Part05StartingInterval.NegativePartitions.NegativeBoundarySmall
import MMSFormal.Part05StartingInterval.NegativePartitions.NegativeBoundaryMiddle
import MMSFormal.Part05StartingInterval.NegativePartitions.NegativeBoundaryLarge
import MMSFormal.Part05StartingInterval.NegativePartitions.NegativeMiddleComplements
import MMSFormal.Part05StartingInterval.NegativePartitions.NegativeRelabel
import Mathlib.Tactic.IntervalCases

namespace MMSFormal.Edition24
open Finset MMS MMS.Sampling
variable {α : Type*} [DecidableEq α]

private theorem boundary_rows (r h : ℕ) (hr : 2 ≤ r) (hr' : r ≤ 10) (hh : 4 ≤ h)
    (hh' : h ≤ 9) (hcap : h ≤ 3*r)
    (R : SignRow h ((3*r+1)-h) (decide (h<9))) :
    boundaryRate r ≤ success univ r (Sum.elim R.x R.y) := by
  have row2 (e : r=2) : boundaryRate r ≤ success univ r (Sum.elim R.x R.y) := by
    subst r
    interval_cases h <;> first
      | omega
      | exact boundary_2_4 R
      | exact boundary_2_5 R
      | exact boundary_2_6 R
  have row3 (e : r=3) : boundaryRate r ≤ success univ r (Sum.elim R.x R.y) := by
    subst r
    interval_cases h <;> first
      | omega
      | exact boundary_3_4 R
      | exact boundary_3_5 R
      | exact boundary_3_6 R
      | exact boundary_3_7 R
      | exact boundary_3_8 R
      | exact boundary_3_9 R
  have row4 (e : r=4) : boundaryRate r ≤ success univ r (Sum.elim R.x R.y) := by
    subst r
    interval_cases h <;> first
      | omega
      | exact boundary_4_4 R
      | exact boundary_4_5 R
      | exact boundary_4_6 R
      | exact boundary_4_7 R
      | exact boundary_4_8 R
      | exact boundary_4_9 R
  have row5 (e : r=5) : boundaryRate r ≤ success univ r (Sum.elim R.x R.y) := by
    subst r
    interval_cases h <;> first
      | omega
      | exact boundary_5_4 R
      | exact boundary_5_5 R
      | exact boundary_5_6 R
      | exact boundary_5_7 R
      | exact boundary_5_8 R
      | exact boundary_5_9 R
  have row6 (e : r=6) : boundaryRate r ≤ success univ r (Sum.elim R.x R.y) := by
    subst r
    interval_cases h <;> first
      | omega
      | exact boundary_6_4 R
      | exact boundary_6_5 R
      | exact boundary_6_6 R
      | exact boundary_6_7 R
      | exact boundary_6_8 R
      | exact boundary_6_9 R
  have row7 (e : r=7) : boundaryRate r ≤ success univ r (Sum.elim R.x R.y) := by
    subst r
    interval_cases h <;> first
      | omega
      | exact boundary_7_4 R
      | exact boundary_7_5 R
      | exact boundary_7_6 R
      | exact boundary_7_7 R
      | exact boundary_7_8 R
      | exact boundary_7_9 R
  have row8 (e : r=8) : boundaryRate r ≤ success univ r (Sum.elim R.x R.y) := by
    subst r
    interval_cases h <;> first
      | omega
      | exact boundary_8_4 R
      | exact boundary_8_5 R
      | exact boundary_8_6 R
      | exact boundary_8_7 R
      | exact boundary_8_8 R
      | exact boundary_8_9 R
  have row9 (e : r=9) : boundaryRate r ≤ success univ r (Sum.elim R.x R.y) := by
    subst r
    interval_cases h <;> first
      | omega
      | exact boundary_9_4 R
      | exact boundary_9_5 R
      | exact boundary_9_6 R
      | exact boundary_9_7 R
      | exact boundary_9_8 R
      | exact boundary_9_9 R
  have row10 (e : r=10) : boundaryRate r ≤ success univ r (Sum.elim R.x R.y) := by
    subst r
    interval_cases h <;> first
      | omega
      | exact boundary_10_4 R
      | exact boundary_10_5 R
      | exact boundary_10_6 R
      | exact boundary_10_7 R
      | exact boundary_10_8 R
      | exact boundary_10_9 R
  interval_cases r <;> first
    | exact row2 rfl
    | exact row3 rfl
    | exact row4 rfl
    | exact row5 rfl
    | exact row6 rfl
    | exact row7 rfl
    | exact row8 rfl
    | exact row9 rfl
    | exact row10 rfl

/-- The sharp lower bound at all nine boundary sizes of the 24-page argument.
This statement quantifies over arbitrary labelled populations of nonnegative total. -/
theorem boundary_population (s : Finset α) (r : ℕ) (hs : s.card = 3*r+1)
    (hr : 2 ≤ r) (hr' : r ≤ 10) (z : α → ℝ) (htotal : 0 ≤ ∑ i ∈ s, z i) :
    boundaryRate r ≤ success s r z := by
  classical
  let A := s.filter (fun i => z i < 0)
  have hA : A ⊆ s := filter_subset _ _
  have neg (i : α) (hi : i ∈ A) : z i < 0 := (mem_filter.mp hi).2
  have pos (i : α) (hi : i ∈ s \ A) : 0 ≤ z i :=
    le_of_not_gt (fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩))
  by_cases few : A.card ≤ 3
  · have avoid := avoid_negatives s A hA r z pos
    have mono := Nat.choose_le_choose r (show 3*r-2 ≤ s.card-A.card by omega)
    unfold boundaryRate success
    rw [hs]
    exact div_le_div_of_nonneg_right (by exact_mod_cast mono.trans avoid) (by positivity)
  let h := min A.card 9
  have hle : h ≤ A.card := Nat.min_le_left .. 
  have h4 : 4 ≤ h := by dsimp [h]; omega
  have h9 : h ≤ 9 := Nat.min_le_right ..
  have hcap : h ≤ 3*r := by
    have hcard := card_le_card hA
    by_contra! bad
    have eq : A = s := eq_of_subset_of_card_le hA (by omega)
    have lt := sum_neg (s:=s) (f:=z) (fun i hi => neg i (eq ▸ hi)) (card_pos.mp (by omega))
    linarith
  obtain ⟨A',sub,sz⟩ := exists_subset_card_eq hle
  have sub' := sub.trans hA
  apply split_population s A' sub' sz (u:=(3*r+1)-h) (by rw [card_sdiff_of_subset sub',hs,sz])
    z _ htotal (fun i hi => (neg i (sub hi)).le) (decide (h<9) = true)
  · intro ha i hi
    have less : h < 9 := of_decide_eq_true ha
    have eq : A' = A := eq_of_subset_of_card_le sub (by rw [sz]; dsimp [h] at less ⊢; omega)
    exact pos i (eq ▸ hi)
  · intro x y total negative outside
    exact boundary_rows r h hr hr' h4 h9 hcap ⟨x,y,total,negative,outside⟩

/-- Sharpness in probability form, witnessed by three negative entries. -/
theorem boundary_attained (s : Finset α) (r : ℕ) (hs : s.card = 3*r+1)
    (hr : 2 ≤ r) : ∃ z : α → ℝ, (∑ i ∈ s, z i) = 0 ∧ success s r z = boundaryRate r := by
  obtain ⟨A,sub,sz⟩ := exists_subset_card_eq (s:=s) (show 3 ≤ s.card by omega)
  obtain ⟨z,hz,win⟩ := three_negative_example s A sub sz hr hs
  exact ⟨z,hz,by simp only [success,win,hs,boundaryRate]⟩

private theorem middle_rows (j : Fin 5) (h : ℕ) (h4 : 4 ≤ h) (hm : h < (complementRow j).marks)
    (R : SignRow h ((complementRow j).m-h) true) :
    (complementRow j).C ≤ success univ (complementRow j).k (Sum.elim R.x R.y) := by
  fin_cases j <;> norm_num [complementRow] at hm <;> interval_cases h <;> first
    | exact complement_0_4 R
    | exact complement_0_5 R
    | exact complement_1_4 R
    | exact complement_1_5 R
    | exact complement_1_6 R
    | exact complement_1_7 R
    | exact complement_1_8 R
    | exact complement_2_4 R
    | exact complement_2_5 R
    | exact complement_3_4 R
    | exact complement_3_5 R
    | exact complement_4_4 R
    | exact complement_4_5 R

/-- The five non-boundary fixed-complement estimates of the 24-page edition. -/
theorem fixed_complement_population (j : Fin 5) (s : Finset α)
    (hs : s.card = (complementRow j).m) (z : α → ℝ) (total : 0 ≤ ∑ i ∈ s, z i) :
    (complementRow j).C ≤ success s (complementRow j).k z := by
  classical
  let A := s.filter (fun i => z i < 0)
  have sub : A ⊆ s := filter_subset _ _
  by_cases few : A.card ≤ 3
  · exact fixed_complement_few_negatives j s hs z few
  by_cases many : (complementRow j).marks ≤ A.card
  · apply fixed_complement_many_negatives j s hs z total many
    intro w hw
    apply boundary_population _ _ (by simp) _ _ w hw
    all_goals fin_cases j <;> decide
  apply split_population s A sub rfl (u:=(complementRow j).m-A.card)
    (by rw [card_sdiff_of_subset sub,hs]) z _ total (fun i hi => (mem_filter.mp hi).2.le) True
  · intro _ i hi
    exact le_of_not_gt (fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩))
  · intro x y ht hn hp
    exact middle_rows j A.card (by omega) (by omega) ⟨x,y,ht,hn,fun _ => hp trivial⟩

end MMSFormal.Edition24
