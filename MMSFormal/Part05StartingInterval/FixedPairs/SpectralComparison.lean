import MMSFormal.Part04LargeEntries.PositiveEntry.DisjointComparison

namespace MMSFormal.Spectral
open Finset MMS.Sampling
/-- The three scalar thresholds from Appendix C that are used in the proof.
The last entry is the bounded-complement target, or the hand fourth-moment
lower bound when that already exceeds the ceiling. -/
structure FixedCase where
  n : ℕ
  k : ℕ
  mark : ℚ
  ceiling : ℚ
  lower : ℚ
  deriving DecidableEq, Repr

noncomputable section

private def FixedCase.R (r : FixedCase) := eigenvalue (r.n-1) (r.k-1) r.k 1
private def FixedCase.S (r : FixedCase) := eigenvalue (r.n-1) (r.k-1) r.k 2
private def FixedCase.B (r : FixedCase) :=
  let h := fourthCoeff (r.n-1) r.k
  max (3*h) (1-3*h) / varianceCoeff (r.n-1) r.k
private def FixedCase.q (r : FixedCase) := densityOdds r.n r.k
private def FixedCase.G (r : FixedCase) := exactOdds r.n r.k r.mark
private def FixedCase.A (r : FixedCase) := r.G/(1+r.G)
private def FixedCase.Z (r : FixedCase) := r.q*r.A
private def FixedCase.t (r : FixedCase) :=
  (((r.ceiling-r.Z)^2/(r.q*(1-r.A)))-r.S-(r.R-2*r.S)*r.Z)/(r.R-r.S)

private def fixedReady (r : FixedCase) : Prop :=
  r.n<5*r.k ∧ 0<(r.mark:ℝ) ∧ 0<r.q ∧ 0≤r.G ∧ r.A<1 ∧ r.Z≤1/2 ∧
  r.Z≤r.ceiling ∧ r.ceiling≤r.q ∧ 2*r.S≤r.R ∧ 1≤r.B ∧
  3*fourthCoeff (r.n-1) r.k ≤ r.B*varianceCoeff (r.n-1) r.k ∧
  1-3*fourthCoeff (r.n-1) r.k ≤ r.B*varianceCoeff (r.n-1) r.k ∧
  0≤r.t ∧ (r.B-1)*r.Z*(1-r.Z)≤r.t^2 ∧
  r.q*(r.S+(r.R-2*r.S)*r.Z+(r.R-r.S)*r.t) ≤ ((r.ceiling:ℝ)-r.Z)^2/(1-r.A) ∧
  (r.ceiling:ℝ)<r.lower

private theorem exactOdds_antitone {n k : ℕ} (hk : 2≤k) (hn : 4*k<n) {m M : ℝ}
    (hm : 0<m) (h : m≤M) : exactOdds n k M ≤ exactOdds n k m := by
  have N : 4*(k:ℝ)<n := by exact_mod_cast hn
  have K : (2:ℝ)≤k := by exact_mod_cast hk
  have nk : 0<(n:ℝ)-k := by linarith
  have c0 : 0<varianceCoeff n k := div_pos (mul_pos (by linarith) nk)
      (mul_pos (by linarith) (by linarith))
  unfold exactOdds
  have hG : 0≤((k:ℝ)-1)/(((n:ℝ)-k)*((n:ℝ)-2)) := div_nonneg (by linarith)
    (mul_nonneg nk.le (by linarith))
  apply mul_le_mul_of_nonneg_left _ hG
  apply sub_le_sub_right
  exact div_le_div_of_nonneg_left (by linarith) (mul_pos c0 (sq_pos_of_pos hm))
    (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hm.le (hm.le.trans h)).mpr h) c0.le)

private theorem fixed_cap {r : FixedCase} {a : ℝ} (a1 : a<1) (g0 : 0≤r.G)
    (bound : a/(1-a) ≤ r.G) : a ≤ r.A := by
  apply (le_div_iff₀ (by linarith : 0<1+r.G)).mpr
  linarith only [(div_le_iff₀ (sub_pos.mpr a1)).mp bound]

variable {α : Type*} [DecidableEq α]

theorem fixed_positive_of_checks (r : FixedCase) (ready : fixedReady r)
    (P : TwoMark.Population α r.n r.k) (hm : (r.mark:ℝ)≤P.M)
    (lb : ComplementBound P r.lower) : (r.k:ℝ)/r.n ≤ P.F := by
  by_contra! fail
  obtain ⟨hn,m0,q0,g0,a1,Z2,zU,Uq,hRS,hB,c1,c2,t0,t2,pass,lt⟩ := ready
  obtain ⟨i,hi,hM⟩ := exists_mem_eq_sup' P.nonempty P.x
  change P.M=P.x i at hM
  have med : (r.mark:ℝ) ≤ P.x i := hM ▸ hm
  have odds := first_loss_odds P hi (m0.trans_le med)
  have cap := fixed_cap (r:=r) odds.1 g0
    (odds.2.1.trans (exactOdds_antitone P.rank P.four m0 med))
  have h := population_upper P hi fail hn r.R r.S r.B le_rfl le_rfl hRS hB c1 c2
  have ht := counterexample_rates P hi fail
  have above := fixed_endpoint (q:=r.q) q0 ht.1.le cap a1 Z2 zU Uq
    (eigenvalue_nonneg ..) hRS hB (Real.sqrt_le_iff.mpr ⟨t0,t2⟩) pass h
  exact (not_le_of_gt (strict_complement_lower P hi (fun C hc hs ht => lt.trans_le (lb C hc hs ht)) ht.1)) above

end
end MMSFormal.Spectral
