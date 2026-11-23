import MMSFormal.PartB_AveragedMoments.FixedSizes.SexticFixed

namespace MMSFormal.Edition24.Sextic.Fixed

def sizes : List (ℕ × ℕ) := [(33,8),(35,8),(37,8),(37,9),(38,9),(40,9),(41,10),(43,10)]

private def hasRow (n k : ℕ) (lo hi cap : ℚ) := rows.any fun r =>
  decide (r.n=n ∧ r.k=k ∧ r.lo=lo ∧ r.hi=hi ∧ r.cap=cap)

private theorem available {n k : ℕ} (hz : (n,k) ∈ sizes) :
    (n=4*k+1 ∨ hasRow n k (13/10) (3/2) (7/10) = true) ∧
    hasRow n k (3/2) (17/10) (3/4) = true ∧ hasRow n k (17/10) (19/10) (3/4) = true := by
  simp only [sizes,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hz
  rcases hz with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    decide +kernel

private theorem covered {α : Type*} [DecidableEq α] {n k : ℕ} {l u a : ℚ}
    (hr : hasRow n k l u a = true) (P : TwoMark.Population α n k)
    (cap : P.M ≤ a) (lo : (l:ℝ) ≤ P.D) (hi : P.D ≤ u) : (k:ℝ)/n ≤ P.F := by
  obtain ⟨r,mem,h⟩ := List.any_eq_true.mp hr
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := of_decide_eq_true h
  exact population mem P cap lo hi

/-- Small-maximum part of the fixed-omission rectangles. The lower D endpoint
on 4k+1, as well as each boundary shared by adjacent columns, is included. -/
theorem small_maximum {α : Type*} [DecidableEq α] {n k : ℕ} (P : TwoMark.Population α n k)
    (size : (n,k) ∈ sizes) (Mhi : P.M ≤ 3/4) (Dlo : 13/10 ≤ P.D) (Dhi : P.D ≤ 19/10)
    (edge : n=4*k+1 → 3/2 ≤ P.D) (early : P.D < 3/2 → P.M ≤ 7/10) : (k:ℝ)/n ≤ P.F := by
  obtain ⟨first,second,third⟩ := available size
  by_cases low : P.D < 3/2
  · rcases first with boundary | row
    · exact (low.not_ge (edge boundary)).elim
    · apply covered row P <;> norm_num <;> first | exact early low | assumption | linarith
  · by_cases middle : P.D ≤ 17/10
    · apply covered second P <;> norm_num <;> linarith
    · apply covered third P <;> norm_num <;> linarith

end MMSFormal.Edition24.Sextic.Fixed
