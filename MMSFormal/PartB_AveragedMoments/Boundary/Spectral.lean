import MMSFormal.PartB_AveragedMoments.Boundary.Inclusion

namespace MMSFormal.Edition24.Sextic.Fixed
open Finset MMS.Sampling Spectral

/-- The three rational ceilings on the conditional positive-complement
probability implied by failure at a boundary size. -/
def ceiling (k : ℕ) : ℚ := if k=8 then 2906/10000 else if k=9 then 2929/10000 else 2947/10000

noncomputable def sharp (k : ℕ) : ℝ := ((3*k-2).choose k : ℝ)/(3*k+1).choose k

private noncomputable def R (k : ℕ) := eigenvalue (4*k) (k-1) k 1
private noncomputable def S (k : ℕ) := eigenvalue (4*k) (k-1) k 2
private noncomputable def B (k : ℕ) :=
  max (3*fourthCoeff (4*k) k) (1-3*fourthCoeff (4*k) k) / varianceCoeff (4*k) k
private noncomputable def q (k : ℕ) := densityOdds (4*k+1) k
private noncomputable def z (k : ℕ) := q k*(31/50)
private noncomputable def t (k : ℕ) :=
  ((((ceiling k:ℝ)-z k)^2/(q k*(1-31/50)))-S k-(R k-2*S k)*z k)/(R k-S k)

set_option maxHeartbeats 1000000 in
private theorem checked {k : ℕ} (hk : k=8 ∨ k=9 ∨ k=10) :
    0 < q k ∧ z k ≤ 1/2 ∧ z k ≤ ceiling k ∧ (ceiling k:ℝ) ≤ q k ∧
    2*S k ≤ R k ∧ 1 ≤ B k ∧
    3*fourthCoeff (4*k) k ≤ B k*varianceCoeff (4*k) k ∧
    1-3*fourthCoeff (4*k) k ≤ B k*varianceCoeff (4*k) k ∧
    0 ≤ t k ∧ (B k-1)*z k*(1-z k) ≤ (t k)^2 ∧
    q k*(S k+(R k-2*S k)*z k+(R k-S k)*t k) ≤ ((ceiling k:ℝ)-z k)^2/(1-31/50) ∧
    (ceiling k:ℝ) < sharp k := by
  rcases hk with rfl|rfl|rfl <;> norm_num [q,z,t,B,S,R,ceiling,densityOdds,varianceCoeff,
    fourthCoeff,eigenvalue,inclusionRate,sharp,Nat.choose,max_def]

theorem boundary_ceiling {α : Type*} [DecidableEq α] {k : ℕ} (P : TwoMark.Population α (4*k+1) k)
    (hk : k=8 ∨ k=9 ∨ k=10) {i : α} (hi : i ∈ P.s) (mark : P.x i = P.M)
    (lo : 7/10 ≤ P.M) (upper : P.M ≤ 9/10) (fail : P.F < (k:ℝ)/(4*k+1:ℕ)) :
    joint (firstLoss P i) (secondWin P i)/Spectral.mean (firstLoss P i) ≤ ceiling k := by
  obtain ⟨q0,z2,zU,Uq,rs,b,c1,c2,t0,t2,pass,-⟩ := checked hk
  have cap := included_loss P hk hi mark lo upper
  have rates := counterexample_rates P hi fail
  have bound := population_upper P hi fail (by omega) (R k) (S k) (B k)
    (by simp [R]) (by simp [S]) rs b (by simpa using c1) (by simpa using c2)
  exact fixed_endpoint (q:=q k) q0 rates.1.le cap (by norm_num) z2 zU Uq
    (eigenvalue_nonneg ..) rs b (Real.sqrt_le_iff.mpr ⟨t0,t2⟩) pass bound

/-- The inclusion branch gives the full population conclusion when the true
3k+1 complements satisfy the sharp count. -/
theorem boundary_inclusion {α : Type*} [DecidableEq α] {k : ℕ} (P : TwoMark.Population α (4*k+1) k)
    (hk : k=8 ∨ k=9 ∨ k=10) (lo : 7/10 ≤ P.M) (upper : P.M ≤ 9/10)
    (lower : ComplementBound P (sharp k)) : (k:ℝ)/(4*k+1:ℕ) ≤ P.F := by
  by_contra! fail
  obtain ⟨i,hi,hM⟩ := exists_mem_eq_sup' P.nonempty P.x
  have ceiling' := boundary_ceiling P hk hi (show P.x i = P.M from hM.symm) lo upper fail
  have low := complement_lower P hi lower (counterexample_rates P hi fail).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,strict⟩ := checked hk
  exact strict.not_ge (low.trans ceiling')

end MMSFormal.Edition24.Sextic.Fixed
