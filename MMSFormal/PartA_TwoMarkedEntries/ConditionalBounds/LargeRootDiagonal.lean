import MMSFormal.PartA_TwoMarkedEntries.ConditionalBounds.LargeRootSlice

/-! The diagonal half of the largest rectangle. Conditional wins include zero. -/
namespace MMSFormal.Certificates.LargeRoot

open Finset MMS MMS.Sampling MMS37 MMS37.Population
noncomputable section

/-- On a slice of density at most a third, the fourth-moment correction does
not exceed the variance coefficient. The parameters are scaled by the same factor. -/
theorem correction_le {m s t : ℝ} (ht : 0 ≤ t) (hm : 3*t < m)
    (hs' : 3*s ≤ m) :
    (s-t)*(m-s-t)/((m-2*t)*(m-3*t)) ≤ s*(m-s)/(m*(m-t)) := by
  have hm0 : 0 < m := by linarith
  have hmr : 0 < m-t := by linarith
  have hml : 0 < m-2*t := by linarith
  have hmd : 0 < m-3*t := by linarith
  apply (div_le_div_iff₀ (mul_pos hml hmd) (mul_pos hm0 hmr)).2
  have hb : s*(m-s) ≤ 2*m^2/9 := by
    nlinarith only [mul_nonneg (show 0 ≤ m-3*s by linarith) (show 0 ≤ 2*m-3*s by linarith)]
  have h1 := mul_le_mul_of_nonneg_left hb (show 0 ≤ 4*m-6*t by linarith)
  have h2 : (4*m-6*t)*(s*(m-s)) ≤ m*(m-t)^2 := by
    nlinarith only [h1,mul_nonneg hm0.le (sq_nonneg (m-3*t))]
  nlinarith only [mul_nonneg ht (sub_nonneg.mpr h2)]

private theorem correction_sixth {m s t : ℝ} (ht : 0 ≤ t) (hm : 3*t < m)
    (hwide : 27*t ≤ m) (hs : 2*m ≤ 9*s) (hs' : 3*s ≤ m) :
    1/6 ≤ (s-t)*(m-s-t)/((m-2*t)*(m-3*t)) := by
  have hm0 : 0 < m := by linarith
  apply (le_div_iff₀ (mul_pos (show 0 < m-2*t by linarith) (show 0 < m-3*t by linarith))).2
  have h1 := mul_nonneg (show 0 ≤ 9*s-2*m by linarith) (show 0 ≤ 7*m-9*s by linarith)
  have h2 := mul_nonneg hm0.le (show 0 ≤ m-27*t by linarith)
  nlinarith only [h1,h2]

/-- The two analytic inequalities used for the no-mark branch. -/
theorem diagonal_neither_coeff {p t M D : ℝ} (hr : InRoot p t M D) :
    let u := branchParameters p t M D .neither
    1/6 ≤ u.h ∧ u.h ≤ u.varianceFactor := by
  have ht := hr.t_lo
  have hp := hr.p_lo
  have hp' := hr.p_hi
  have h11 := hr.rank_floor
  have h4 := hr.four_floor
  change 1/6 ≤ (p-0*t-t)*(1-2*t-(p-0*t)-t) / _ ∧ _
  simp only [zero_mul,sub_zero]
  constructor
  · apply correction_sixth ht <;> linarith
  · apply correction_le ht <;> linarith

/-- The maximum-only conditional variance is at most one quarter above the diagonal. -/
theorem diagonal_variance {p t M D : ℝ} (hr : InRoot p t M D) (hMD : M ≤ D)
    (hH : 0 ≤ energy p t M D) :
    (branchParameters p t M D .maximumOnly).varianceFactor * energy p t M D ≤ 1/4 := by
  let c := p*(1-p)/(1-t)
  have ht := hr.t_lo
  have hp := hr.p_lo
  have hp' := hr.p_hi
  have h11 := hr.rank_floor
  have h4 := hr.four_floor
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < 1-p := by linarith
  have ht1 : 0 < 1-t := by linarith
  have ht2 : 0 < 1-2*t := by linarith
  have ht3 : 0 < 1-3*t := by linarith
  have hc : 1/6 ≤ c := by
    apply (le_div_iff₀ ht1).2
    nlinarith only [mul_nonneg (show 0 ≤ p-2/9 by linarith) (show 0 ≤ 7/9-p by linarith),ht]
  have hc0 : 0 < c := by linarith
  have hvar : (branchParameters p t M D .maximumOnly).varianceFactor ≤ c := by
    have h := correction_le (m:=1) (s:=p) ht (by linarith) (by linarith)
    convert h using 1 <;> dsimp [branchParameters,c] <;> ring
  have reciprocal : c * ((1-t)/(p*(1-p))) = 1 := by
    dsimp [c]
    field_simp
  have hap : 0 ≤ (M-D)^2*t/(1-2*t) := by positivity
  have hce : c * energy p t M D ≤ 1 - c*(M^2+D^2) := by
    dsimp only [energy]
    nlinarith only [mul_nonneg hc0.le hap,reciprocal]
  have hmag : 9/2 ≤ M^2+D^2 := by
    nlinarith only [sq_nonneg (M-3/2),sq_nonneg (D-3/2),hr.M_lo,hMD]
  have hcost := mul_le_mul hc hmag (by norm_num : (0:ℝ) ≤ 9/2) hc0.le
  linarith only [mul_le_mul_of_nonneg_right hvar hH,hce,hcost]

private theorem diagonal_mass {p t M D : ℝ} (hr : InRoot p t M D) :
    let u j := (branchParameters p t M D j).mass
    3/4*p ≤ u .maximumOnly ∧ 3*u .maximumOnly ≤ u .neither ∧ ∀ j, 0 ≤ u j := by
  have hp := hr.p_lo
  have hp' := hr.p_hi
  have ht := hr.t_lo
  have h11 := hr.rank_floor
  have h4 := hr.four_floor
  have den : 0 < 1-t := by linarith
  dsimp only [branchParameters]
  refine ⟨?_,?_,?_⟩
  · apply (le_div_iff₀ den).2
    nlinarith only [mul_nonneg (show 0 ≤ p by linarith) (show 0 ≤ 1/4-p+3/4*t by linarith)]
  · rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ den.le
    nlinarith only [mul_nonneg (show 0 ≤ 1-p by linarith) (show 0 ≤ 1-4*p-t by linarith)]
  · intro j
    cases j <;> apply div_nonneg _ den.le <;> apply mul_nonneg <;> linarith

/-- Finite fourth-moment probability inequality for a nonnegative shift, including ties. -/
private theorem shifted_veraar {ι : Type*} (s : Finset ι) (j : ℕ) (hj : j ≤ s.card)
    (Y : Finset ι → ℝ) (d w u : ℝ) (hd : 0 ≤ d)
    (hy : average s j Y = 0) (h2 : average s j (fun t => Y t ^ 2) = w)
    (h4 : average s j (fun t => Y t ^ 4) ≤ u) :
    4641/10000 * w^2 ≤ Branch.win s j Y d * u := by
  classical
  let N : ℝ := s.card.choose j
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Nat.choose_pos hj
  have e1 := (div_eq_zero_iff.mp hy).resolve_right hN.ne'
  have e2 : (∑ t ∈ s.powersetCard j, Y t ^ 2) = w*N :=
    (div_eq_iff hN.ne').mp h2
  have e4 : (∑ t ∈ s.powersetCard j, Y t ^ 4) ≤ u*N := (div_le_iff₀ hN).mp h4
  have I₀ := MMS.finiteVeraar_sharp (s.powersetCard j) Y e1
  have hc : (4641/10000 : ℝ) ≤ 2*Real.sqrt 3-3 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg (3:ℝ)]
  have count : (∑ t ∈ s.powersetCard j, if 0 < Y t then (1:ℝ) else 0) ≤
      Branch.win s j Y d * N := by
    unfold Branch.win average
    change _ ≤ _ / N * N
    rw [div_mul_cancel₀ _ hN.ne']
    apply sum_le_sum
    intro t _
    split_ifs <;> linarith
  have hnon : 0 ≤ Branch.win s j Y d := by
    apply average_nonneg
    intro _ _; split <;> norm_num
  have mono := mul_le_mul count e4 (sum_nonneg (fun t _ => by positivity) : 0 ≤ ∑ t ∈ s.powersetCard j, Y t ^ 4)
      (mul_nonneg hnon hN.le)
  rw [e2] at I₀
  apply le_of_mul_le_mul_right (a := N^2) _ (sq_pos_of_pos hN)
  calc
    _ = (4641/10000)*(w*N)^2 := by ring
    _ ≤ (2*Real.sqrt 3-3)*(w*N)^2 := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
    _ ≤ _ := I₀
    _ ≤ _ := mono
    _ = _ := by ring

/-- Veraar's bound on the no-mark branch, with a separate proof for zero energy. -/
theorem neither_probability {α : Type*} [DecidableEq α] (s : Finset α) (y : α → ℝ)
    (k : ℕ) (hj : k ≤ s.card) (hn : 4 ≤ s.card) (hz : ∑ i ∈ s, y i = 0)
    {d : ℝ} (hd : 0 ≤ d) (hl : 1/6 ≤ fourthCoeff s.card k)
    (hu : fourthCoeff s.card k ≤ varianceCoeff s.card k) :
    1547/10000 ≤ branchProb s k y d := by
  let H := powerSum y s 2
  let v := varianceCoeff s.card k
  let h := fourthCoeff s.card k
  let Y := fun (T : Finset α) => ∑ i ∈ T, y i
  have hH : 0 ≤ H := sum_nonneg fun i _ => sq_nonneg (y i)
  rcases hH.eq_or_lt with hzero | hpos
  · have he (i : α) (hi : i ∈ s) : y i = 0 := by
      have hsingle : y i ^ 2 ≤ H := single_le_sum (fun j (_ : j ∈ s) => sq_nonneg (y j)) hi
      nlinarith only [hsingle,hzero,sq_nonneg (y i)]
    rw [branchProb_zero s k hj y d he hd]
    norm_num
  have hv : 0 < v := by dsimp [v]; linarith
  have hfirst : average s k Y = 0 := first_moment y s k (by omega) hj hz
  have hsecond : average s k (fun T => Y T ^ 2) = v*H := second_moment y s k (by omega) hj hz
  have hfourth : average s k (fun T => Y T ^ 4) ≤ 3*(v*H)^2 := by
    dsimp only [Y]
    rw [fourth_moment y s k hn hj hz]
    have h4 : 0 ≤ powerSum y s 4 := sum_nonneg fun i _ => by positivity
    have A : v*(1-6*h)*powerSum y s 4 ≤ 0 := by
      apply mul_nonpos_of_nonpos_of_nonneg _ h4
      exact mul_nonpos_of_nonneg_of_nonpos hv.le (by dsimp [h]; linarith)
    change v*(1-6*h)*powerSum y s 4 + 3*v*h*H^2 ≤ _
    nlinarith only [A,mul_nonneg (mul_nonneg hv.le (show 0 ≤ v-h by exact sub_nonneg.mpr hu)) (sq_nonneg H)]
  have b := shifted_veraar s k hj Y d (v*H) _ hd hfirst hsecond hfourth
  change 4641/10000*(v*H)^2 ≤ branchProb s k y d * (3*(v*H)^2) at b
  apply le_of_mul_le_mul_right (a := (v*H)^2) _ (sq_pos_of_pos (mul_pos hv hpos))
  nlinarith only [b,sq_nonneg (v*H)]

/-- A real finite population on the upper half of the largest rectangle
wins with probability at least its sampling density. -/
theorem diagonal_frame {α : Type*} [DecidableEq α] {n k : ℕ} {M D F : ℝ}
    (hk : 11 ≤ k) (hn : 4*k < n) (f : ResidualFrame α n k M D F)
    (hr : InRoot ((k:ℝ)/n) (1/(n:ℝ)) M D) (hMD : M ≤ D) : (k:ℝ)/n ≤ F := by
  let p : ℝ := k/n
  let t : ℝ := 1/n
  let u := branchParameters p t M D
  let B := fun j => branchProb f.s (k-j.count) f.y (u j).mean
  let H := energy p t M D
  have hEn : 0 ≤ H := by
    change 0 ≤ energy _ _ _ _
    rw [← f.norm_eq]
    exact sum_nonneg fun i _ => sq_nonneg _
  have card := f.card_eq
  have ph (j : Marks) := branchParameters_physical n k (by omega) (by omega) M D j
  have d₀ : 0 ≤ (u .neither).mean := by
    rw [(ph .neither).1]
    simp only [Marks.shift,Marks.count,Nat.sub_zero,zero_add]
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hMD)) (by positivity)
  have d₁ : 3/2 ≤ (u .maximumOnly).mean := by
    rw [(ph .maximumOnly).1]
    simp only [Marks.shift]
    exact le_trans hr.M_lo (le_add_of_nonneg_right
      (div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hMD)) (by positivity)))
  have b₀ : 3/20 ≤ B .neither := by
    obtain ⟨hlo,hup⟩ := diagonal_neither_coeff hr
    rw [(ph .neither).2.2.1,← card] at hlo
    rw [(ph .neither).2.2.1,(ph .neither).2.1,← card] at hup
    exact (by norm_num : (3:ℝ)/20 ≤ 1547/10000).trans
      (neither_probability f.s f.y _ (by change k-0 ≤ _; omega) (by omega) f.centered d₀ hlo hup)
  let j := k-Marks.maximumOnly.count
  let w := (u .maximumOnly).varianceFactor*H
  have hw : w = varianceCoeff f.s.card j*powerSum f.y f.s 2 := by
    dsimp only [w,H,j]; rw [(ph .maximumOnly).2.1,card,f.norm_eq]
  have hb' : j ≤ f.s.card := by dsimp [j,Marks.count]; omega
  have vpos : 0 ≤ varianceCoeff f.s.card j := by
    unfold varianceCoeff
    have bound : (j:ℝ) ≤ f.s.card := by exact_mod_cast hb'
    have cs : (0:ℝ) < f.s.card-1 := by
      have : 4 ≤ f.s.card := by omega
      have : (4:ℝ) ≤ f.s.card := by exact_mod_cast this
      linarith
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr bound))
      (mul_nonneg (by positivity) cs.le)
  have w0 : 0 ≤ w := hw ▸ mul_nonneg vpos (sum_nonneg fun i _ => sq_nonneg _)
  have w1 : w ≤ 1/4 := diagonal_variance hr hMD hEn
  have b₁ : 9/10 ≤ B .maximumOnly := by
    let d := (u .maximumOnly).mean
    have hd : 0 < d := by dsimp [d]; linarith
    have hh := Branch.cantelli_lower f.s j hb' (fun T => ∑ i ∈ T, f.y i) hd w0
      (first_moment f.y f.s j (by omega) hb' f.centered)
      (by rw [hw]; exact second_moment f.y f.s j (by omega) hb' f.centered)
    apply le_trans _ hh
    apply (le_div_iff₀ (add_pos_of_pos_of_nonneg (sq_pos_of_pos hd) w0)).2
    nlinarith only [sq_nonneg (d-3/2),d₁,w1]
  obtain ⟨hm₁, hm₀, hm⟩ := diagonal_mass hr
  have hrest (j : Marks) : 0 ≤ (u j).mass*B j := mul_nonneg (hm j) (branchProb_nonneg ..)
  rw [f.success_eq]
  change p ≤ (u .neither).mass * B .neither + (u .minimumOnly).mass * B .minimumOnly +
    (u .maximumOnly).mass * B .maximumOnly + (u .both).mass * B .both
  have hzero := mul_le_mul_of_nonneg_left b₀ (hm .neither)
  have hone := mul_le_mul_of_nonneg_left b₁ (hm .maximumOnly)
  have hpos : 0 ≤ p := (by norm_num : (0:ℝ) ≤ 2/9).trans hr.p_lo
  change 3/4*p ≤ (u .maximumOnly).mass at hm₁
  change 3*(u .maximumOnly).mass ≤ (u .neither).mass at hm₀
  change (u .neither).mass * (3/20) ≤ _ at hzero
  change (u .maximumOnly).mass * (9/10) ≤ _ at hone
  linarith only [hm₁,hm₀,hzero,hone,hrest .minimumOnly,hrest .both,hpos]

end
end MMSFormal.Certificates.LargeRoot
