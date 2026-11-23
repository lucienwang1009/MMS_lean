import MMSFormal.Part05StartingInterval.NegativePartitions.NegativePackets
import Mathlib.Tactic.FinCases

namespace MMSFormal.Edition24
open Finset MMS MMS.Sampling

/-- Five non-boundary complement populations in the order of the 24-page table.
The reduced population has size 3r+1 and sample size r, and each packet has d labels. -/
structure ComplementRow where
  r : ℕ
  d : ℕ
  marks : ℕ
  b : ℕ
  numerator : ℕ
  denominator : ℕ

def complementRow : Fin 5 → ComplementRow :=
  ![⟨4,2,6,1,18886,82225⟩,⟨2,4,9,2,16190,69069⟩,⟨9,1,6,1,1292,5655⟩,
    ⟨3,3,6,1,79981,350610⟩,⟨5,2,6,1,22977,100688⟩]

def ComplementRow.m (R : ComplementRow) := (3*R.r+1)*R.d+1
def ComplementRow.k (R : ComplementRow) := R.r*R.d
noncomputable def ComplementRow.C (R : ComplementRow) : ℝ := R.numerator / (R.denominator : ℝ)
noncomputable def boundaryRate (r : ℕ) : ℝ := ((3*r-2).choose r:ℝ) / (3*r+1).choose r

private theorem complement_arithmetic (j : Fin 5) :
    let R := complementRow j
    (R.k < R.m ∧ R.b < R.marks) ∧
      (R.C = ((R.marks:ℝ) * ((R.m:ℝ) - R.k) * boundaryRate R.r / R.m -
        ∑ i ∈ range R.b, ((R.b:ℝ)-i) * layerMass R.m R.marks R.k i) /
          ((R.marks:ℝ)-R.b)) ∧
      R.C ≤ ((R.m-3).choose R.k:ℝ)/R.m.choose R.k := by
  fin_cases j <;> norm_num [complementRow,ComplementRow.C,ComplementRow.m,ComplementRow.k,
    boundaryRate,layerMass,layerWays,Finset.sum_range_succ,Nat.choose_eq_descFactorial_div_factorial,
    Nat.descFactorial,Nat.factorial]

/-- The five deletion estimates, conditional only on the sharp bound at rank r.
For populations with at least the required number of negative labels, this yields
the tabulated complement probability for the actual population. -/
theorem fixed_complement_many_negatives {α : Type*} [DecidableEq α] (j : Fin 5)
    (s : Finset α) (hs : s.card = (complementRow j).m) (x : α → ℝ)
    (total : 0 ≤ ∑ i ∈ s, x i)
    (many : (complementRow j).marks ≤ (s.filter (fun i => x i < 0)).card)
    (boundary : ∀ w : Fin (3*(complementRow j).r+1) → ℝ,
      0 ≤ ∑ i, w i → boundaryRate (complementRow j).r ≤ success univ (complementRow j).r w) :
    (complementRow j).C ≤ success s (complementRow j).k x := by
  let R := complementRow j
  obtain ⟨⟨hk,hb⟩,eqC,-⟩ := complement_arithmetic j
  obtain ⟨A,subset,sz⟩ := exists_subset_card_eq many
  have hA : A ⊆ s := subset.trans (filter_subset _ _)
  have neg : ∀ i ∈ A, x i < 0 := fun i hi => (mem_filter.mp (subset hi)).2
  have rate := negative_deletion s A hA R.k R.b (hs ▸ hk) (sz ▸ hb) x (boundaryRate R.r)
    total neg (fun t ht ht' => packet_rate (m:=3*R.r+1) (t:=R.r) (d:=R.d) (by omega)
      (boundaryRate R.r) boundary t (by rw [ht,hs]; simp [ComplementRow.m,R]) x ht')
  rw [eqC]
  simpa only [hs,sz,R] using rate

/-- At most three negatives suffice for the tabulated constants at all five
non-boundary sizes, by counting the k-sets avoiding all of them. -/
theorem fixed_complement_few_negatives {α : Type*} [DecidableEq α] (j : Fin 5)
    (s : Finset α) (hs : s.card = (complementRow j).m) (x : α → ℝ)
    (few : (s.filter (fun i => x i < 0)).card ≤ 3) :
    (complementRow j).C ≤ success s (complementRow j).k x := by
  let A := s.filter (fun i => x i < 0)
  obtain ⟨⟨hk,-⟩,-,hC⟩ := complement_arithmetic j
  have count := avoid_negatives s A (filter_subset _ _) (complementRow j).k x (by
    intro i hi
    exact le_of_not_gt (fun h => (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,h⟩)))
  have mono := Nat.choose_le_choose (complementRow j).k (show s.card-3 ≤ s.card-A.card by
    dsimp [A]; omega)
  rw [←hs] at hC
  apply hC.trans
  unfold success
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast mono.trans count

end MMSFormal.Edition24
