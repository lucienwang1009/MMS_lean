import MMSFormal.PartA_TwoMarkedEntries.Induction.PaddingInduction

namespace MMSFormal.Edition24
open Finset MMS MMS.Sampling MMS37 MMS37.Population
open MMSFormal.Certificates.LargeRoot
noncomputable section
variable {α : Type*} [DecidableEq α] {n k : ℕ}

inductive OmitBand | lower | middle | upper deriving DecidableEq

namespace OmitBand

def lo : OmitBand → ℝ | .lower => 2/9 | .middle => 4/19 | .upper => 1/5
def hi : OmitBand → ℝ | .lower => 1/4 | .middle => 2/9 | .upper => 4/19
def rank : OmitBand → ℕ | .lower => 11 | .middle => 9 | .upper => 8
def start : OmitBand → ℝ | .lower => 7/10 | _ => 3/5
def depth : OmitBand → ℝ | .upper => 31/20 | _ => 3/2
private def amin : OmitBand → ℝ | .lower => 1/5 | .middle => 19/100 | .upper => 9/50
private def vmin (b : OmitBand) := b.lo*(1-b.lo)
private def cap (b : OmitBand) := b.hi+b.hi/(1-b.hi)
private def minMean (b : OmitBand) := (1-b.amin)*b.start+b.amin*b.depth

private theorem constants (b : OmitBand) :
    0 < b.lo ∧ b.hi ≤ 1/4 ∧ 8 ≤ b.rank ∧ 0 ≤ b.amin ∧ 0 < b.start ∧ b.start ≤ b.depth ∧
    0 < b.minMean ∧ 0 ≤ b.cap ∧ b.cap ≤ 1 ∧ 0 ≤ b.vmin ∧
    b.cap*(1-b.vmin*(b.start^2+b.depth^2)) ≤ (1-b.cap)*b.minMean^2 := by
  cases b <;> norm_num [lo,hi,rank,minMean,amin,start,depth,cap,vmin]

private theorem frac_lower (b : OmitBand) {p t : ℝ} (hp : b.lo ≤ p)
    (bound : (b.rank:ℝ)*t ≤ p) (hden : 0 < 1-2*t) : b.amin ≤ (p-t)/(1-2*t) := by
  apply (le_div_iff₀ hden).mpr
  cases b <;> norm_num [lo,rank,amin] at * <;> linarith

end OmitBand

/-- Larger maxima in the three uniform omission bands. At n ≥ 4k+2 the
branch omitting both extrema uses induction at rank k. The other retained
branch uses the mean and variance of the actual residual sample. -/
theorem uniform_interior (band : OmitBand) (P : TwoMark.Population α n k)
    (hk : band.rank ≤ k) (hp : band.lo ≤ (k:ℝ)/n) (hp' : (k:ℝ)/n ≤ band.hi)
    (hsize : 4*k+2 ≤ n) (ih : Smaller α n)
    (hM : band.start ≤ P.M) (hD : band.depth ≤ P.D) (hMD : P.M ≤ P.D) : (k:ℝ)/n ≤ P.F := by
  obtain ⟨lo0,upper,rank8,amin0,a0,ad,L0,q0,q1,v0,test⟩ := band.constants
  let M := P.M
  let D := P.D
  obtain ⟨f,_⟩ := twoMarkFrame P (by linarith)
  let p : ℝ := k/n
  let t : ℝ := 1/n
  let u := branchParameters p t M D
  let B := fun j => branchProb f.s (k-j.count) f.y (u j).mean
  let H := energy p t M D
  have hn := P.four
  have k8 : 8 ≤ k := rank8.trans hk
  have smaller : Star α (n-2) k := ih (by omega) (by omega) (by omega)
  have npos : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have bound : (band.rank:ℝ)*t ≤ p := by
    dsimp [t,p]; rw [mul_one_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hk) npos.le
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht8 : 8*t ≤ p := (mul_le_mul_of_nonneg_right (by exact_mod_cast rank8) ht).trans bound
  change _ ≤ p at hp
  change p ≤ _ at hp'
  have hp0 := lo0.trans_le hp
  have hp4 := hp'.trans upper
  have h1 : 0 < 1-t := by linarith
  have h2 : 0 < 1-2*t := by linarith
  have h3 : 0 < 1-p := by linarith
  have hH : 0 ≤ H := by rw [show H = powerSum f.y f.s 2 from f.norm_eq.symm]; exact sum_nonneg fun _ _ => sq_nonneg _
  have card := f.card_eq
  have d0 : 0 ≤ (u .neither).mean := by
    change 0 ≤ 0+(p-0*t)*(D-M)/(1-2*t)
    simp only [zero_mul,sub_zero,zero_add]
    exact div_nonneg (mul_nonneg hp0.le (sub_nonneg.mpr hMD)) h2.le
  have b0 : p/(1-2*t) ≤ B .neither := by
    have h := branchProb_of_star_of_mean f.s f.y k (u .neither).mean (card ▸ smaller) (by omega)
      (by omega) (by simpa [f.centered] using d0)
    have en : p/(1-2*t)=(k:ℝ)/f.s.card := by
      rw [card,Nat.cast_sub (by omega : 2≤n),Nat.cast_ofNat]
      dsimp [p,t]
      rw [show 1-2*(1/(n:ℝ))=((n:ℝ)-2)/n by field_simp]
      exact div_div_div_cancel_right₀ npos.ne' _ _
    exact en ▸ h
  let c := p*(1-p)/(1-t)
  let w := (u .maximumOnly).varianceFactor*H
  let l := k-Marks.maximumOnly.count
  have hcs : band.vmin ≤ c := by
    apply (le_div_iff₀ h1).mpr
    dsimp [OmitBand.vmin] at v0 ⊢
    nlinarith only [mul_nonneg (sub_nonneg.mpr hp)
      (show 0 ≤ 1-p-band.lo by linarith),mul_nonneg v0 ht]
  have hc : 0 ≤ c := v0.trans hcs
  have hratio : (u .maximumOnly).varianceFactor ≤ c := by
    have h := correction_le (m:=1) (s:=p) ht (by linarith) (by linarith)
    convert h using 1 <;> dsimp [u,branchParameters,c] <;> ring
  have cost : band.start^2+band.depth^2 ≤ M^2+D^2 :=
    add_le_add (sq_le_sq' (by dsimp [M]; linarith) hM) (sq_le_sq' (by dsimp [D]; linarith) hD)
  have reciprocal : c*((1-t)/(p*(1-p)))=1 := by dsimp [c]; field_simp
  have correction : 0 ≤ (M-D)^2*t/(1-2*t) := by positivity
  have wupper : w ≤ 1-band.vmin*(band.start^2+band.depth^2) := by
    have h := mul_le_mul_of_nonneg_right hratio hH
    change w ≤ c*H at h
    dsimp [H,energy] at h
    nlinarith only [h,reciprocal,mul_nonneg hc correction,mul_le_mul hcs cost (by positivity) hc]
  have ph := branchParameters_physical n k (by omega) (by omega) M D .maximumOnly
  have hew : w=varianceCoeff f.s.card l*powerSum f.y f.s 2 := by
    dsimp only [w,l,H]; rw [ph.2.1,card,f.norm_eq]
  have hl : l ≤ f.s.card := by dsimp [l,Marks.count]; omega
  have hsecond : average f.s l (fun T => (∑ i ∈ T,f.y i)^2)=w := by
    rw [hew]; exact second_moment _ _ _ (by omega) hl f.centered
  have w0 : 0 ≤ w := hsecond ▸ average_nonneg fun _ _ => sq_nonneg _
  let a := (p-t)/(1-2*t)
  have amin : band.amin ≤ a := band.frac_lower hp bound h2
  have ap : a ≤ p := by
    apply (div_le_iff₀ h2).mpr
    nlinarith only [mul_nonneg (show 0 ≤ 1-2*p by linarith) ht]
  have au : a ≤ band.hi := ap.trans hp'
  have oneA : 0 ≤ 1-a := by linarith
  have hmean : band.minMean ≤ (u .maximumOnly).mean := by
    change _ ≤ M+(p-1*t)*(D-M)/(1-2*t)
    rw [one_mul,←div_mul_eq_mul_div]
    change _ ≤ M+a*(D-M)
    dsimp [OmitBand.minMean]
    change band.start ≤ M at hM
    change band.depth ≤ D at hD
    nlinarith only [mul_le_mul_of_nonneg_left hM oneA,
      mul_le_mul_of_nonneg_left hD (amin0.trans amin),
      mul_nonneg (sub_nonneg.mpr amin) (sub_nonneg.mpr ad)]
  have b1 : band.cap ≤ B .maximumOnly := by
    have md := L0.trans_le hmean
    have hc' := Branch.cantelli_lower f.s l hl (fun T => ∑ i ∈ T,f.y i) md w0
      (first_moment _ _ _ (by omega) hl f.centered) hsecond
    apply le_trans _ hc'
    apply (le_div_iff₀ (add_pos_of_pos_of_nonneg (sq_pos_of_pos md) w0)).mpr
    nlinarith only [test,mul_le_mul_of_nonneg_left wupper q0,
      mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith : -(u .maximumOnly).mean ≤ band.minMean) hmean)
        (sub_nonneg.mpr q1)]
  have odds : (p-t)/(1-p) ≤ band.hi/(1-band.hi) := by
    apply (div_le_div_iff₀ h3 (by linarith)).mpr
    nlinarith only [hp',mul_nonneg ht (show 0 ≤ 1-band.hi by linarith)]
  have b1' : (p-t)/(1-2*t)+(p-t)/(1-p) ≤ B .maximumOnly := (add_le_add au odds).trans b1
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
  change p ≤ P.F
  rw [f.success_eq]
  change p ≤ (u .neither).mass*B .neither + (u .minimumOnly).mass*B .minimumOnly +
    (u .maximumOnly).mass*B .maximumOnly + (u .both).mass*B .both
  linarith only [identity,mul_le_mul_of_nonneg_left b0 (masses .neither),
    mul_le_mul_of_nonneg_left b1' (masses .maximumOnly),others .minimumOnly,others .both]

end
end MMSFormal.Edition24
