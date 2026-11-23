import MMSFormal.PartA_TwoMarkedEntries.ConditionalBounds.LargeRootDiagonal
import MMSFormal.PartA_TwoMarkedEntries.ConditionalBounds.LargeRootPopulation

namespace MMSFormal.TwoMark
open Finset MMS MMS.Sampling MMS37 MMS37.Population
open MMSFormal.Certificates.LargeRoot
noncomputable section

/-- Scalar sufficient conditions for the no-mark and maximum-only branches. -/
def CornerTest (p t m d L b : ℝ) : Prop :=
  let u := branchParameters p t m d
  0 < L ∧ L ≤ 1 ∧ 0 ≤ b ∧ b ≤ 1 ∧
  (3*(u .neither).h)*L ≤ 4641/10000*(u .neither).varianceFactor ∧
  (1-3*(u .neither).h)*L ≤ 4641/10000*(u .neither).varianceFactor ∧
  b*((u .maximumOnly).varianceFactor*((1-t)/(p*(1-p))-m^2-d^2)) ≤
    (1-b)*(u .maximumOnly).mean^2 ∧
  p ≤ (u .neither).mass*L+(u .maximumOnly).mass*b

open private shifted_veraar from MMSFormal.PartA_TwoMarkedEntries.ConditionalBounds.LargeRootDiagonal

private theorem no_mark {α : Type*} [DecidableEq α] (s : Finset α) (y : α → ℝ)
    {k : ℕ} (hj : k < s.card) (hk : 0 < k) (hn : 4 ≤ s.card) (hz : ∑ i ∈ s, y i = 0)
    {d L : ℝ} (hd : 0 ≤ d) (hL : 0 < L) (hL1 : L ≤ 1)
    (hlo : 3*fourthCoeff s.card k*L ≤ 4641/10000*varianceCoeff s.card k)
    (hhi : (1-3*fourthCoeff s.card k)*L ≤ 4641/10000*varianceCoeff s.card k) :
    L ≤ branchProb s k y d := by
  let H := powerSum y s 2
  let c := varianceCoeff s.card k
  let h := fourthCoeff s.card k
  let Y := fun (T : Finset α) => ∑ i ∈ T, y i
  have hN : (4:ℝ) ≤ s.card := by exact_mod_cast hn
  have hK : (0:ℝ) < k := by exact_mod_cast hk
  have hK' : (k:ℝ) < s.card := by exact_mod_cast hj
  have hc : 0 < c := div_pos (mul_pos hK (sub_pos.mpr hK')) (mul_pos (by linarith) (by linarith))
  have hH : 0 ≤ H := sum_nonneg fun i _ => sq_nonneg _
  have hone (i : α) (hi : i ∈ s) : y i^2 ≤ H := single_le_sum (fun j (_ : j ∈ s) => sq_nonneg (y j)) hi
  rcases hH.eq_or_lt with hzero | hpos
  · have hy (i : α) (hi : i ∈ s) : y i = 0 := by nlinarith only [hone i hi,hzero,sq_nonneg (y i)]
    rw [branchProb_zero s k hj.le y d hy hd]
    exact hL1
  have h4₀ : 0 ≤ powerSum y s 4 := sum_nonneg fun i _ => by positivity
  have h4' : powerSum y s 4 ≤ H^2 := by
    calc
      _ ≤ ∑ i ∈ s, y i^2*H := sum_le_sum fun i hi => by
        nlinarith only [mul_nonneg (sq_nonneg (y i)) (sub_nonneg.mpr (hone i hi))]
      _ = H^2 := by rw [← sum_mul]; change H*H = H^2; ring
  have em (a b : ℝ) (ha : 0 ≤ a) (hb : a ≤ b) :
      L*((1-6*h)*a+3*h*b) ≤ (4641/10000*c)*b := by
    have hb' := ha.trans hb
    by_cases hs : 0 ≤ 1-6*h
    · nlinarith only [mul_nonneg (mul_nonneg hL.le hs) (sub_nonneg.mpr hb),
        mul_le_mul_of_nonneg_right hhi hb']
    · nlinarith only [mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hL.le (le_of_not_ge hs)) ha,
        mul_le_mul_of_nonneg_right hlo hb']
  have hf : average s k (fun T => Y T ^ 4) ≤ (4641/10000)*(c*H)^2/L := by
    apply (le_div_iff₀ hL).2
    dsimp only [Y]
    rw [fourth_moment y s k hn hj.le hz]
    change (c*(1-6*h)*_+3*c*h*H^2)*L ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left (em _ _ h4₀ h4') hc.le]
  have Hprob := shifted_veraar s k hj.le Y d (c*H) _ hd
    (first_moment y s k (by omega) hj.le hz) (second_moment y s k (by omega) hj.le hz) hf
  have hw : 0 < (4641/10000:ℝ)*(c*H)^2 := by positivity
  change 4641/10000*(c*H)^2 ≤ branchProb s k y d * (4641/10000*(c*H)^2/L) at Hprob
  rw [← mul_div_assoc] at Hprob
  exact le_of_mul_le_mul_left (by nlinarith only [(le_div_iff₀ hL).mp Hprob] :
    (4641/10000*(c*H)^2)*L ≤ (4641/10000*(c*H)^2)*branchProb s k y d) hw

/-- The probability conclusion for a real population above the diagonal.
Only scalar conditions at the lower corner of the extrema box are required. -/
theorem corner {α : Type*} [DecidableEq α] {n k : ℕ} (P : Population α n k)
    (hsep : 0 < P.M+P.D) (hMD : P.M ≤ P.D) {m d L b : ℝ} (hm : 0 < m) (hd : 0 ≤ d)
    (hM : m ≤ P.M) (hD : d ≤ P.D) (test : CornerTest ((k:ℝ)/n) (1/(n:ℝ)) m d L b) :
    (k:ℝ)/n ≤ P.F := by
  let p : ℝ := k/n
  let t : ℝ := 1/n
  let u := branchParameters p t P.M P.D
  let v := branchParameters p t m d
  obtain ⟨f,_⟩ := twoMarkFrame P hsep
  let B := fun j => branchProb f.s (k-j.count) f.y (u j).mean
  let H := energy p t P.M P.D
  have hk := P.rank
  have hn := P.four
  have N : (8:ℝ) < n := by exact_mod_cast (show 8 < n by omega)
  have Npos : (0:ℝ) < n := by linarith
  have hp : 0 < p := div_pos (by exact_mod_cast (show 0 < k by omega)) Npos
  have hp' : p ≤ 1/4 := (div_le_iff₀ Npos).2 (by
    have : 4*(k:ℝ)<n := by exact_mod_cast hn
    linarith)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : t < 1/8 := (div_lt_div_iff₀ Npos (by norm_num : (0:ℝ)<8)).2 (by linarith)
  have htp : t ≤ p := div_le_div_of_nonneg_right (by exact_mod_cast (show 1 ≤ k by omega)) Npos.le
  have hV : 0 < 1-2*t := by linarith
  rcases test with ⟨hL,hL',hb,hb',hflo,hfhi,hwtest,hmass⟩
  let r := (p-t)/(1-2*t)
  have hr : 0 ≤ r := div_nonneg (by linarith) hV.le
  have hr' : r < 1 := (div_lt_one hV).2 (by linarith)
  have shift (M D : ℝ) : (branchParameters p t M D .maximumOnly).mean =
      (1-r)*M+r*D := by dsimp [branchParameters,r]; ring
  have hmean : (v .maximumOnly).mean ≤ (u .maximumOnly).mean := by
    rw [show (v .maximumOnly).mean = _ from shift m d,show (u .maximumOnly).mean = _ from shift P.M P.D]
    exact add_le_add (mul_le_mul_of_nonneg_left hM (by linarith)) (mul_le_mul_of_nonneg_left hD hr)
  have vpos : 0 < (v .maximumOnly).mean := by
    rw [show (v .maximumOnly).mean = _ from shift m d]
    exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) hm) (mul_nonneg hr hd)
  have pos := vpos.trans_le hmean
  have card := f.card_eq
  have ph (j : Marks) := branchParameters_physical n k (by omega) (by omega) P.M P.D j
  have d₀ : 0 ≤ (u .neither).mean := by
    rw [(ph .neither).1]
    simp only [Marks.shift,Marks.count,Nat.sub_zero,zero_add]
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hMD)) (by positivity)
  have b₀ : L ≤ B .neither := by
    change 3*(u .neither).h*L ≤ 4641/10000*(u .neither).varianceFactor at hflo
    change (1-3*(u .neither).h)*L ≤ 4641/10000*(u .neither).varianceFactor at hfhi
    rw [(ph .neither).2.2.1,(ph .neither).2.1,← card] at hflo hfhi
    exact no_mark f.s f.y (by change k-0 < _; omega) (by change 0 < k-0; omega)
      (by omega) f.centered d₀ hL hL' hflo hfhi
  let j := k-Marks.maximumOnly.count
  let w := (u .maximumOnly).varianceFactor*H
  have ev : 0 ≤ (u .maximumOnly).varianceFactor := by
    change 0 ≤ (p-1*t)*(1-2*t-(p-1*t))/((1-2*t)*(1-2*t-t))
    apply div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg hV.le (by linarith))
  have hw : w = varianceCoeff f.s.card j*powerSum f.y f.s 2 := by
    dsimp only [w,H,j]; rw [(ph .maximumOnly).2.1,card,f.norm_eq]
  have hj : j ≤ f.s.card := by dsimp [j,Marks.count]; omega
  have w0 : 0 ≤ w := by rw [hw,← second_moment f.y f.s j (by omega) hj f.centered]; exact average_nonneg fun _ _ => sq_nonneg _
  have var : w ≤ (v .maximumOnly).varianceFactor*((1-t)/(p*(1-p))-m^2-d^2) := by
    apply mul_le_mul_of_nonneg_left _ ev
    change energy p t P.M P.D ≤ _
    unfold energy
    have cost : 0 ≤ (P.M-P.D)^2*t/(1-2*t) := by positivity
    linarith only [cost,sq_le_sq' (by linarith) hM, sq_le_sq' (by linarith) hD]
  have b₁ : b ≤ B .maximumOnly := by
    have hh := Branch.cantelli_lower f.s j hj (fun T => ∑ i ∈ T, f.y i) pos w0
      (first_moment f.y f.s j (by omega) hj f.centered)
      (by rw [hw]; exact second_moment f.y f.s j (by omega) hj f.centered)
    apply le_trans _ hh
    apply (le_div_iff₀ (add_pos_of_pos_of_nonneg (sq_pos_of_pos pos) w0)).2
    change b*((v .maximumOnly).varianceFactor*((1-t)/(p*(1-p))-m^2-d^2)) ≤ (1-b)*(v .maximumOnly).mean^2 at hwtest
    nlinarith only [mul_le_mul_of_nonneg_left var hb,hwtest,
      mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hmean) (sub_nonneg.mpr hb')]
  have nonneg (j : Marks) : 0 ≤ (u j).mass := by
    cases j <;> apply div_nonneg _ (by linarith) <;> apply mul_nonneg <;> linarith
  have hrest (j : Marks) : 0 ≤ (u j).mass*B j := mul_nonneg (nonneg j) (branchProb_nonneg ..)
  change p ≤ _ at hmass
  change p ≤ (u .neither).mass*L+(u .maximumOnly).mass*b at hmass
  rw [show P.F = _ from f.success_eq]
  change p ≤ (u .neither).mass*B .neither + (u .minimumOnly).mass*B .minimumOnly +
    (u .maximumOnly).mass*B .maximumOnly + (u .both).mass*B .both
  linarith only [hmass,mul_le_mul_of_nonneg_left b₀ (nonneg .neither),
    mul_le_mul_of_nonneg_left b₁ (nonneg .maximumOnly),hrest .minimumOnly,hrest .both]

/-- Common analytic corner for both continuous upper bands. -/
theorem continuous_corner {α : Type*} [DecidableEq α] {n k : ℕ} (P : Population α n k)
    (hp : 1/5 ≤ (k:ℝ)/n ∧ (k:ℝ)/n ≤ 2/9) (ht : 0 ≤ 1/(n:ℝ) ∧ 1/(n:ℝ) ≤ 1/38)
    (hM : 7/5 ≤ P.M) (hD : 8/5 ≤ P.D) (hMD : P.M ≤ P.D) : (k:ℝ)/n ≤ P.F := by
  apply corner P (by linarith) hMD (by norm_num : (0:ℝ) < 7/5) (by norm_num : (0:ℝ) ≤ 8/5)
    hM hD (L := 13/100) (b := 7/8)
  generalize (k:ℝ)/n = p at hp ⊢
  generalize 1/(n:ℝ) = t at ht ⊢
  let u := branchParameters p t (7/5) (8/5)
  have hp₀ : 0 < p := by linarith [hp.1]
  have hp₁ : 0 < 1-p := by linarith [hp.2]
  have ht₁ : 0 < 1-t := by linarith [ht.2]
  have ht₂ : 0 < 1-2*t := by linarith [ht.2]
  have ht₃ : 0 < 1-3*t := by linarith [ht.2]
  have ht₄ : 0 < 1-4*t := by linarith [ht.2]
  have ht₅ : 0 < 1-5*t := by linarith [ht.2]
  have shift := mul_nonneg (show 0 ≤ p-1/5 by linarith [hp.1]) (show 0 ≤ 4/5-p-2*t by linarith [hp.2,ht.2])
  have c₀ : 3/20 ≤ (u .neither).varianceFactor := by
    change 3/20 ≤ (p-0*t)*(1-2*t-(p-0*t))/((1-2*t)*(1-2*t-t))
    apply (le_div_iff₀ (mul_pos ht₂ (by linarith))).2
    nlinarith only [shift, mul_nonneg ht.1 (show 0 ≤ 7/20-9/10*t by linarith [ht.2])]
  have h₀ : 19/120 ≤ (u .neither).h := by
    change 19/120 ≤ (p-0*t-t)*(1-2*t-(p-0*t)-t)/((1-2*t-2*t)*(1-2*t-3*t))
    apply (le_div_iff₀ (mul_pos (by linarith) (by linarith))).2
    nlinarith only [shift, mul_nonneg ht.1 (show 0 ≤ 1/40-t/6 by linarith [ht.2])]
  have h₁ : (u .neither).h ≤ (u .neither).varianceFactor := by
    have h := correction_le (m:=1-2*t) (s:=p) ht.1 (by linarith) (by linarith [hp.2,ht.2])
    simpa [u,branchParameters] using h
  let c := p*(1-p)/(1-t)
  have hc : 4/25 ≤ c := by
    apply (le_div_iff₀ ht₁).2
    nlinarith only [mul_nonneg (show 0 ≤ p-1/5 by linarith [hp.1]) (show 0 ≤ 4/5-p by linarith [hp.2]),ht.1]
  have hv : (u .maximumOnly).varianceFactor ≤ c := by
    have h := correction_le (m:=1) (s:=p) ht.1 (by linarith) (by linarith [hp.2])
    convert h using 1 <;> dsimp [u,branchParameters,c] <;> ring
  have hv₀ : 0 ≤ (u .maximumOnly).varianceFactor := by
    change 0 ≤ (p-1*t)*(1-2*t-(p-1*t))/((1-2*t)*(1-2*t-t))
    exact div_nonneg (mul_nonneg (by linarith [ht.2,hp.1]) (by linarith [ht.2,hp.2]))
      (mul_nonneg ht₂.le (by linarith))
  let E := (1-t)/(p*(1-p))-(7/5)^2-(8/5)^2
  have hw : (u .maximumOnly).varianceFactor*E ≤ 173/625 := by
    by_cases he : 0 ≤ E
    · have inverse : c*((1-t)/(p*(1-p))) = 1 := by dsimp [c]; field_simp
      have mul := mul_le_mul_of_nonneg_right hv he
      dsimp only [E] at mul ⊢
      nlinarith only [mul,inverse,hc]
    · exact (mul_nonpos_of_nonneg_of_nonpos hv₀ (le_of_not_ge he)).trans (by norm_num)
  have hm : 7/5 ≤ (u .maximumOnly).mean := by
    change 7/5 ≤ 7/5+(p-1*t)*(8/5-7/5)/(1-2*t)
    apply le_add_of_nonneg_right
    exact div_nonneg (mul_nonneg (by linarith [hp.1,ht.2]) (by norm_num)) ht₂.le
  have mass1 : 7/9*p ≤ (u .maximumOnly).mass := by
    apply (le_div_iff₀ ht₁).2
    nlinarith only [mul_nonneg hp₀.le (show 0 ≤ 2/9-p+7/9*t by linarith [hp.2,ht.1])]
  have mass0 : (10/3)*(u .maximumOnly).mass ≤ (u .neither).mass := by
    change (10/3)*(p*(1-p)/(1-t)) ≤ (1-p)*(1-p-t)/(1-t)
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ ht₁.le
    nlinarith only [mul_nonneg hp₁.le (show 0 ≤ 1-13/3*p-t by linarith [hp.2,ht.2])]
  refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,?_,?_,?_,?_⟩
  · change 3*(u .neither).h*(13/100) ≤ 4641/10000*(u .neither).varianceFactor
    linarith only [c₀,h₁]
  · change (1-3*(u .neither).h)*(13/100) ≤ 4641/10000*(u .neither).varianceFactor
    linarith only [c₀,h₀]
  · change (7/8)*((u .maximumOnly).varianceFactor*E) ≤ (1-7/8)*(u .maximumOnly).mean^2
    nlinarith only [hw,hm,sq_nonneg ((u .maximumOnly).mean-7/5)]
  · change p ≤ (u .neither).mass*(13/100)+(u .maximumOnly).mass*(7/8)
    linarith only [hp₀,mass0,mass1]

end
end MMSFormal.TwoMark
