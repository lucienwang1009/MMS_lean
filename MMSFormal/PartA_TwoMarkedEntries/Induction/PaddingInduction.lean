import MMSFormal.PartA_TwoMarkedEntries.Induction.PaddingCoupling
import MMSFormal.Part02MainResults.Induction
import MMSFormal.PartA_TwoMarkedEntries.ConditionalBounds.LargeRootPopulation
import MMSFormal.PartA_TwoMarkedEntries.ConditionalBounds.LargeRootDiagonal

/-! Appendix A: applying the smaller-population induction hypotheses to the two
actual conditional branches. -/

namespace MMSFormal.Edition24
open Finset MMS MMS.Sampling MMS37 MMS37.Population
open MMSFormal.Certificates.LargeRoot MMSFormal.LowerBand
noncomputable section

variable {α : Type*} [DecidableEq α] {n k : ℕ} {M D F : ℝ}

/-- On the D ≥ M side one needs only the induction hypothesis on n-2. The
weaker corner M ≥ 1 already suffices throughout the paper's two rectangles. -/
theorem upper_inductive_frame (hk : 11 ≤ k) (hn : 4*k<n) (hdens : 2*n≤9*k)
    (f : ResidualFrame α n k M D F) (smaller : Star α (n-2) k)
    (hM : 1 ≤ M) (hMD : M ≤ D) : (k:ℝ)/n ≤ F := by
  let p : ℝ := k/n
  let t : ℝ := 1/n
  let u := branchParameters p t M D
  let B := fun j => branchProb f.s (k-j.count) f.y (u j).mean
  let H := energy p t M D
  have hr := inRoot_of_ranks (M:=3/2) (D:=3/2) hk hn hdens (by norm_num) (by norm_num)
  have hp : 2/9 ≤ p := hr.p_lo
  have hp' : p ≤ 1/4 := hr.p_hi
  have ht : 0 ≤ t := hr.t_lo
  have h11 : 11*t ≤ p := hr.rank_floor
  have h1 : 0 < 1-t := by linarith
  have h2 : 0 < 1-2*t := by linarith
  have h3 : 0 < 1-p := by linarith
  have hp0 : 0 < p := by linarith
  have hH : 0 ≤ H := by rw [show H = powerSum f.y f.s 2 from f.norm_eq.symm]; exact sum_nonneg fun _ _ => sq_nonneg _
  have card := f.card_eq
  have d0 : 0 ≤ (u .neither).mean := by
    change 0 ≤ 0+(p-0*t)*(D-M)/(1-2*t)
    simp only [zero_mul,sub_zero,zero_add]
    exact div_nonneg (mul_nonneg hp0.le (sub_nonneg.mpr hMD)) h2.le
  have b0 : p/(1-2*t) ≤ B .neither := by
    have h := branchProb_of_star_of_mean f.s f.y k (u .neither).mean (card ▸ smaller) (by omega)
      (by omega) (by simpa [f.centered] using d0)
    have npos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have en : p/(1-2*t)=(k:ℝ)/f.s.card := by
      rw [card,Nat.cast_sub (by omega : 2≤n),Nat.cast_ofNat]
      dsimp [p,t]
      rw [show 1-2*(1/(n:ℝ))=((n:ℝ)-2)/n by field_simp]
      exact div_div_div_cancel_right₀ npos.ne' _ _
    exact en ▸ h
  let c := p*(1-p)/(1-t)
  let w := (u .maximumOnly).varianceFactor*H
  let l := k-Marks.maximumOnly.count
  have hcs : (1:ℝ)/6 ≤ c := by
    apply (le_div_iff₀ h1).mpr
    nlinarith only [ht,mul_nonneg (show 0≤p-2/9 by linarith) (show 0≤7/9-p by linarith)]
  have hc : 0 ≤ c := by linarith
  have hratio : (u .maximumOnly).varianceFactor ≤ c := by
    have h := correction_le (m:=1) (s:=p) ht (by linarith) (by linarith)
    convert h using 1 <;> dsimp [u,branchParameters,c] <;> ring
  have cost : 2 ≤ M^2+D^2 := by nlinarith only [sq_nonneg (M-1),sq_nonneg (D-1),hM,hMD]
  have reciprocal : c*((1-t)/(p*(1-p)))=1 := by dsimp [c]; field_simp
  have correction : 0 ≤ (M-D)^2*t/(1-2*t) := by positivity
  have wupper : w ≤ 2/3 := by
    have h := mul_le_mul_of_nonneg_right hratio hH
    change w ≤ c*H at h
    dsimp [H,energy] at h
    nlinarith only [h,reciprocal,mul_nonneg hc correction,mul_le_mul hcs cost (by norm_num) hc]
  have ph := branchParameters_physical n k (by omega) (by omega) M D .maximumOnly
  have hew : w=varianceCoeff f.s.card l*powerSum f.y f.s 2 := by
    dsimp only [w,l,H]; rw [ph.2.1,card,f.norm_eq]
  have hl : l ≤ f.s.card := by dsimp [l,Marks.count]; omega
  have hsecond : average f.s l (fun T => (∑ i ∈ T,f.y i)^2)=w := by
    rw [hew]; exact second_moment _ _ _ (by omega) hl f.centered
  have w0 : 0 ≤ w := hsecond ▸ average_nonneg fun _ _ => sq_nonneg _
  have hmean : 1 ≤ (u .maximumOnly).mean := by
    change 1 ≤ M+(p-1*t)*(D-M)/(1-2*t)
    exact hM.trans (le_add_of_nonneg_right (div_nonneg (mul_nonneg (by linarith) (sub_nonneg.mpr hMD)) h2.le))
  have b1 : (7:ℝ)/12 ≤ B .maximumOnly := by
    have md : 0<(u .maximumOnly).mean := by linarith
    have hc' := Branch.cantelli_lower f.s l hl (fun T => ∑ i ∈ T,f.y i) md w0
      (first_moment _ _ _ (by omega) hl f.centered) hsecond
    apply le_trans _ hc'
    apply (le_div_iff₀ (add_pos_of_pos_of_nonneg (sq_pos_of_pos md) w0)).mpr
    nlinarith only [hmean,sq_nonneg ((u .maximumOnly).mean-1),wupper]
  have amax : (p-t)/(1-2*t) ≤ 1/4 := (div_le_iff₀ h2).mpr (by linarith)
  have bmax : (p-t)/(1-p) ≤ 1/3 := (div_le_iff₀ h3).mpr (by linarith)
  have b1' : (p-t)/(1-2*t)+(p-t)/(1-p) ≤ B .maximumOnly := by linarith
  have masses (j : Marks) : 0 ≤ (u j).mass := by
    cases j <;> apply div_nonneg _ h1.le <;> apply mul_nonneg <;> linarith
  have others (j : Marks) : 0 ≤ (u j).mass * B j := mul_nonneg (masses j) (branchProb_nonneg ..)
  have identity : (u .neither).mass*(p/(1-2*t))+
      (u .maximumOnly).mass*((p-t)/(1-2*t)+(p-t)/(1-p)) = p := by
    change (1-p)*(1-p-t)/(1-t)*(p/(1-2*t))+p*(1-p)/(1-t)*_ = p
    field_simp [h1.ne',h2.ne',h3.ne']
    ring_nf
    field_simp [show 1-t*2 ≠ 0 by linarith]
    ring
  rw [f.success_eq]
  change p ≤ (u .neither).mass*B .neither + (u .minimumOnly).mass*B .minimumOnly +
    (u .maximumOnly).mass*B .maximumOnly + (u .both).mass*B .both
  linarith only [identity,mul_le_mul_of_nonneg_left b0 (masses .neither),
    mul_le_mul_of_nonneg_left b1' (masses .maximumOnly),others .minimumOnly,others .both]

/-- The D ≥ M parts of both induction rectangles, away from 4k+1, directly
for the paper's normalized physical population. -/
theorem upper_inductive_population (P : Population α n k) (hsize : 4*k+2 ≤ n)
    (ih : Smaller α n)
    (hM : 1 ≤ P.M) (hMD : P.M ≤ P.D) : (k:ℝ)/n ≤ P.F := by
  obtain ⟨f,_⟩ := residualFrame_supported P (by linarith)
  exact upper_inductive_frame P.rank P.four P.density f
    (ih (by omega) (by have := P.rank; omega) (by omega)) hM hMD

/-- On the M ≥ D side, both marks can be kept: the true conditional mean is
nonnegative and n-2 is an admissible smaller size at rank k-2. -/
theorem both_inductive_frame (hk : 4 ≤ k) (hn : 4*k<n)
    (f : ResidualFrame α n k M D F) (ih : Smaller α n) (hDM : D≤M) :
    ((k-2:ℕ):ℝ)/f.s.card ≤
      branchProb f.s (k-2) f.y (branchParameters ((k:ℝ)/n) (1/(n:ℝ)) M D .both).mean := by
  have hc := f.card_eq
  have hm : 0 < (f.s.card:ℝ) := by exact_mod_cast (show 0<f.s.card by omega)
  have hj : ((k-2:ℕ):ℝ) ≤ f.s.card := by exact_mod_cast (show k-2 ≤ f.s.card by omega)
  apply branchProb_of_star_of_mean _ _ _ _ (ih (by omega) (by omega) (by omega)) (by omega) (by omega)
  rw [f.centered,mul_zero,zero_div,add_zero,
    (branchParameters_physical n k (by omega) (by omega) M D .both).1]
  change 0 ≤ M-D+ ((k-2:ℕ):ℝ)*(D-M)/((n-2:ℕ):ℝ)
  rw [←hc]
  suffices h : -(M-D) ≤ ((k-2:ℕ):ℝ)*(D-M)/(f.s.card:ℝ) by linarith
  apply (le_div_iff₀ hm).mpr
  nlinarith only [mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr hDM)]

/-- After the 11 induction step, the two retained conditional probabilities
need only satisfy the short margin displayed in Appendix A. -/
theorem lower_inductive_margin (hk : 11 ≤ k) (hn : 4*k<n) (hdens : 2*n≤9*k)
    (f : ResidualFrame α n k M D F) (ih : Smaller α n) (hDM : D ≤ M)
    (short : let p : ℝ := k/n; let t : ℝ := 1/n
             let B j := branchProb f.s (k-Marks.count j) f.y (branchParameters p t M D j).mean
             1+(p-t)/(1-2*t) ≤ (1-p-t)/p*B .neither + B .maximumOnly) :
    (k:ℝ)/n ≤ F := by
  let p : ℝ := k/n
  let t : ℝ := 1/n
  let u := branchParameters p t M D
  let B := fun j => branchProb f.s (k-j.count) f.y (u j).mean
  have hr := inRoot_of_ranks (M:=3/2) (D:=3/2) hk hn hdens (by norm_num) (by norm_num)
  have hp : 2/9 ≤ p := hr.p_lo
  have hp' : p ≤ 1/4 := hr.p_hi
  have ht : 0 ≤ t := hr.t_lo
  have h11 : 11*t ≤ p := hr.rank_floor
  have h1 : 0 < 1-t := by linarith
  have h2 : 0 < 1-2*t := by linarith
  have h3 : 0 < 1-p := by linarith
  have hp0 : 0 < p := by linarith
  have npos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have frac : (p-2*t)/(1-2*t) = ((k-2:ℕ):ℝ)/f.s.card := by
    rw [f.card_eq,Nat.cast_sub (by omega : 2≤k),Nat.cast_sub (by omega : 2≤n),Nat.cast_ofNat]
    dsimp [p,t]
    rw [show 1-2*(1/(n:ℝ))=((n:ℝ)-2)/n by field_simp,
      show (k:ℝ)/n-2*(1/(n:ℝ))=((k:ℝ)-2)/n by ring]
    exact div_div_div_cancel_right₀ npos.ne' _ _
  have b2 : (p-2*t)/(1-2*t) ≤ B .both :=
    frac ▸ both_inductive_frame (by omega) hn f ih hDM
  have masses (j : Marks) : 0 ≤ (u j).mass := by
    cases j <;> apply div_nonneg _ h1.le <;> apply mul_nonneg <;> linarith
  have extra : 0 ≤ (u .minimumOnly).mass * B .minimumOnly :=
    mul_nonneg (masses _) (branchProb_nonneg ..)
  change 1+(p-t)/(1-2*t) ≤ (1-p-t)/p*B .neither + B .maximumOnly at short
  have hshort := mul_le_mul_of_nonneg_left short (masses .maximumOnly)
  have replace : (u .maximumOnly).mass*((1-p-t)/p)=(u .neither).mass := by
    change p*(1-p)/(1-t)*((1-p-t)/p)=(1-p)*(1-p-t)/(1-t)
    field_simp
  rw [mul_add,mul_add,←mul_assoc,replace] at hshort
  have identity : (u .maximumOnly).mass*(1+(p-t)/(1-2*t)) +
      (u .both).mass*((p-2*t)/(1-2*t)) = p := by
    change p*(1-p)/(1-t)*(1+(p-t)/(1-2*t))+p*(p-t)/(1-t)*((p-2*t)/(1-2*t))=p
    field_simp
    ring_nf
    field_simp [show 1-t*2 ≠ 0 by linarith]
    ring
  rw [f.success_eq]
  change p ≤ (u .neither).mass*B .neither + (u .minimumOnly).mass*B .minimumOnly +
    (u .maximumOnly).mass*B .maximumOnly + (u .both).mass*B .both
  linarith only [identity,hshort,mul_le_mul_of_nonneg_left b2 (masses .both),extra]

end
end MMSFormal.Edition24
