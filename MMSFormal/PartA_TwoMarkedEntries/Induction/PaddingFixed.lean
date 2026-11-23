import MMSFormal.PartA_TwoMarkedEntries.Induction.PaddingCoupling
import MMSFormal.Part02MainResults.Induction
import MMSFormal.PartA_TwoMarkedEntries.ConditionalBounds.LargeRootPopulation

/-! The larger-M half of Appendix C's five fixed-size omission reductions. -/
namespace MMSFormal.Edition24
open Finset MMS MMS.Sampling MMS37 MMS37.Population
open MMSFormal.Certificates.LargeRoot
noncomputable section
variable {α : Type*} [DecidableEq α] {n k : ℕ} {M D F : ℝ}

def FixedInteriorSize (n k : ℕ) : Prop :=
  (n=35 ∧ k=8) ∨ (n=37 ∧ k=8) ∨ (n=38 ∧ k=9) ∨ (n=40 ∧ k=9) ∨ (n=43 ∧ k=10)

private def fixedScore (n k : ℕ) : Prop :=
  let p : ℝ := k/n
  let t : ℝ := 1/n
  let u := branchParameters p t 0 0
  let a := ((k-1:ℕ):ℝ)/(n-2:ℕ)
  let q := a + ((k-1:ℕ):ℝ)/((n:ℝ)-k)
  let L := (1-a)*(7/10)+a*(13/10)
  let U := (u .maximumOnly).varianceFactor*((1-t)/(p*(1-p))-(7/10)^2-(13/10)^2)
  0 ≤ a ∧ a ≤ 1 ∧ 0 < L ∧ 0 ≤ q ∧ q ≤ 1 ∧
    0 ≤ (u .maximumOnly).varianceFactor ∧ q*U ≤ (1-q)*L^2 ∧
    p ≤ (u .neither).mass*((k:ℝ)/(n-2:ℕ))+(u .maximumOnly).mass*q ∧
    ∀ j : Marks, 0 ≤ (u j).mass

private theorem fixed_test (sizes : FixedInteriorSize n k) : fixedScore n k := by
  rcases sizes with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    norm_num [fixedScore,branchParameters] <;> intro j <;> cases j <;> norm_num

theorem fixed_interior_population (P : TwoMark.Population α n k) (sizes : FixedInteriorSize n k)
    (ih : Smaller α n) (hM : 7/10 ≤ P.M) (hD : 13/10 ≤ P.D) (hMD : P.M ≤ P.D) :
    (k:ℝ)/n ≤ P.F := by
  obtain ⟨f,_⟩ := twoMarkFrame P (by linarith)
  let p : ℝ := k/n
  let t : ℝ := 1/n
  let u := branchParameters p t P.M P.D
  let B := fun j => branchProb f.s (k-Marks.count j) f.y (u j).mean
  let a := ((k-1:ℕ):ℝ)/(n-2:ℕ)
  let q := a+((k-1:ℕ):ℝ)/((n:ℝ)-k)
  let L := (1-a)*(7/10)+a*(13/10)
  let H := energy p t P.M P.D
  let v := (u .maximumOnly).varianceFactor
  let w := v*H
  let l := k-Marks.maximumOnly.count
  have checks := fixed_test sizes
  change 0 ≤ a ∧ a ≤ 1 ∧ 0 < L ∧ 0 ≤ q ∧ q ≤ 1 ∧ 0 ≤ v ∧
    q*(v*((1-t)/(p*(1-p))-(7/10)^2-(13/10)^2)) ≤ (1-q)*L^2 ∧
    p ≤ (u .neither).mass*((k:ℝ)/(n-2:ℕ))+(u .maximumOnly).mass*q ∧ _ at checks
  obtain ⟨ha,ha',hL,hq,hq',hv,hscore,htarget,hmass⟩ := checks
  have masses (j : Marks) : 0 ≤ (u j).mass := by
    have hm := hmass j
    cases j <;> exact hm
  have big : 4*k+2 ≤ n := by
    rcases sizes with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have hk := P.rank
  have card := f.card_eq
  have npos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have cn : (2:ℝ)<n := by exact_mod_cast (show 2<n by omega)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have h2 : 0 < 1-2*t := by
    dsimp [t]
    rw [show 1-2*(1/(n:ℝ))=((n:ℝ)-2)/n by field_simp]
    exact div_pos (sub_pos.mpr cn) npos
  have ph (j : Marks) := branchParameters_physical n k (by omega) hk P.M P.D j
  have d0 : 0 ≤ (u .neither).mean := by
    rw [(ph .neither).1]
    simp only [Marks.count,Marks.shift,Nat.sub_zero,zero_add]
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hMD)) (by positivity)
  have b0 : (k:ℝ)/(n-2:ℕ) ≤ B .neither := by
    rw [←card]
    apply branchProb_of_star_of_mean _ _ _ _ (ih (by omega) (by omega) (by omega)) (by omega) (by omega)
    simpa [f.centered] using d0
  have mL : L ≤ (u .maximumOnly).mean := by
    rw [(ph .maximumOnly).1]
    change (1-a)*(7/10) + a*(13/10) ≤ P.M+((k-1:ℕ):ℝ)*(P.D-P.M)/(n-2:ℕ)
    rw [←div_mul_eq_mul_div]
    change _ ≤ P.M+a*(P.D-P.M)
    linarith only [mul_le_mul_of_nonneg_left hM (sub_nonneg.mpr ha'),mul_le_mul_of_nonneg_left hD ha]
  have cap : (7/10:ℝ)^2+(13/10:ℝ)^2 ≤ P.M^2+P.D^2 := by
    exact add_le_add (sq_le_sq' (by linarith) hM) (sq_le_sq' (by linarith) hD)
  have energyCap : H ≤ (1-t)/(p*(1-p))-(7/10)^2-(13/10)^2 := by
    dsimp [H,energy]
    linarith only [cap,show 0 ≤ (P.M-P.D)^2*t/(1-2*t) by positivity]
  have hw : w=varianceCoeff f.s.card l*powerSum f.y f.s 2 := by
    dsimp only [w,v,l,H]
    rw [(ph .maximumOnly).2.1,card,f.norm_eq]
  have hl : l ≤ f.s.card := by dsimp [l,Marks.count]; omega
  have hsecond : average f.s l (fun T => (∑ i ∈ T,f.y i)^2)=w := by
    rw [hw]; exact second_moment _ _ _ (by omega) hl f.centered
  have w0 : 0 ≤ w := hsecond ▸ average_nonneg fun _ _ => sq_nonneg _
  have md := hL.trans_le mL
  have b1 : q ≤ B .maximumOnly := by
    apply le_trans _ (Branch.cantelli_lower f.s l hl (fun T => ∑ i ∈ T,f.y i) md w0
        (first_moment _ _ _ (by omega) hl f.centered) hsecond)
    apply (le_div_iff₀ (add_pos_of_pos_of_nonneg (sq_pos_of_pos md) w0)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left energyCap hv) hq,
      hscore,mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith : -(u .maximumOnly).mean ≤ L) mL)
        (sub_nonneg.mpr hq'),show w=v*H from rfl]
  have extra (j : Marks) : 0 ≤ (u j).mass*B j := mul_nonneg (masses j) (branchProb_nonneg ..)
  rw [f.success_eq]
  change p ≤ (u .neither).mass*B .neither+(u .minimumOnly).mass*B .minimumOnly+
    (u .maximumOnly).mass*B .maximumOnly+(u .both).mass*B .both
  linarith only [mul_le_mul_of_nonneg_left b0 (masses .neither),
    mul_le_mul_of_nonneg_left b1 (masses .maximumOnly),htarget,extra .both,extra .minimumOnly]

end
end MMSFormal.Edition24
