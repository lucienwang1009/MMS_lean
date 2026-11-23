import MMSFormal.PartA_TwoMarkedEntries.Induction.PaddingInduction

namespace MMSFormal.Edition24
open Finset MMS MMS.Sampling MMS37 MMS37.Population
open MMSFormal.Certificates.LargeRoot MMSFormal.LowerBand
noncomputable section
variable {α : Type*} [DecidableEq α] {n k : ℕ} {M D F : ℝ}

/-- The padding bound on the physical 00 branch, including zero residual energy. -/
theorem boundary_neither (f : ResidualFrame α n k M D F) (hk : 2 ≤ k) (hn : n=4*k+1)
    (hMD : M ≤ D) (spare : ∃ a : α, a ∉ f.s) :
    let m : ℝ := f.s.card
    let H := energy ((k:ℝ)/n) (1/(n:ℝ)) M D
    (1-H/(H+(m+1)^2*(D-M)^2/m))/4 ≤ branchProb f.s k f.y
      (branchParameters ((k:ℝ)/n) (1/(n:ℝ)) M D .neither).mean := by
  obtain ⟨a,ha⟩ := spare
  let m : ℝ := f.s.card
  let T := D-M
  let x (i : α) := f.y i+T/m
  have hc := f.card_eq
  have hm : 0 < m := by dsimp [m]; exact_mod_cast (show 0<f.s.card by omega)
  have hx : ∑ i ∈ f.s,x i=T := by
    simp only [x,sum_add_distrib,f.centered,zero_add,sum_const,nsmul_eq_mul]
    change m*(T/m)=T
    field_simp
  have hy : center f.s x=f.y := by
    funext i
    simp only [center,hx,x]
    exact add_sub_cancel_right .. 
  have res := padding_cantelli f.s x hx (sub_nonneg.mpr hMD) a ha 3 (k-1) (by omega) (by omega)
  simp only [hy,f.norm_eq,Nat.cast_ofNat,show (3:ℝ)+1=4 by norm_num,
    show k-1+1=k by omega] at res
  rw [branchProb_recenter,hx,hy] at res
  rw [(branchParameters_physical n k (by omega) hk M D .neither).1]
  simpa only [Marks.count,Marks.shift,Nat.sub_zero,zero_add,hc,T] using res

/-- Fourth-moment Cantelli on the actual sample sum. This version has no
division by the variance and therefore also applies when the variance is zero. -/
private theorem squared_win (s : Finset α) (j : ℕ) (hj : j ≤ s.card) (Y : Finset α → ℝ)
    {d w : ℝ} (hd : 0<d) (h : w<d^2)
    (h2 : average s j (fun T => Y T^2)=w) (h4 : average s j (fun T => Y T^4) ≤ 3*w^2) :
    (d^2-w)^2/((d^2-w)^2+2*w^2) ≤ Branch.win s j Y d := by
  let V := fun T => w-Y T^2
  let v := average s j (fun T => (V T)^2)
  have v0 : 0≤v := average_nonneg fun _ _ => sq_nonneg _
  have mean : average s j V = 0 := by
    dsimp [V]
    simp_rw [sub_eq_add_neg,←neg_one_mul (Y _^2)]
    simp only [average_add,average_const _ _ hj,average_mul,h2]
    ring
  have ex (T : Finset α) : (V T)^2 = w^2+(-2*w)*Y T^2+Y T^4 := by dsimp [V]; ring
  have cap : v ≤ 2*w^2 := by
    dsimp [v]; simp_rw [ex]
    rw [average_add,average_add,average_const _ _ hj,average_mul,h2]
    linarith
  have hc := Branch.cantelli_lower s j hj V (sub_pos.mpr h) v0 mean (rfl : _=v)
  apply le_trans _ (le_trans hc ?_)
  · exact div_le_div_of_nonneg_left (sq_nonneg _) (add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr h)) v0)
      (by linarith)
  · apply average_mono
    intro T _
    dsimp only [V]
    split_ifs <;> try norm_num
    nlinarith only [mul_pos (show 0 < -Y T-d by linarith) (show 0 < -Y T+d by linarith),
      ‹0 ≤ d^2-w+(w-Y T^2)›]

/-- Scalar checks for one interval of the first boundary rectangle. -/
private def firstBoundaryTest (a a' d f₀ f₁ : ℝ) : Prop :=
  let S := a^2+d^2
  let E := 16/3-S
  let U := 1-3*S/16
  let L := (77*a+23*d)/100
  let G := 45*(d-a')^2
  0 ≤ a ∧ 0 ≤ d ∧ 0 < L ∧ 0 ≤ f₀ ∧ f₀ ≤ 1/4 ∧ 0 ≤ f₁ ∧ f₁ ≤ 1 ∧
    4/3 ≤ 3*f₀+f₁ ∧
    (f₀ ≤ 1547/10000 ∨ (a'<d ∧ 4*f₀*E ≤ (1-4*f₀)*G)) ∧
    (f₁*U ≤ (1-f₁)*L^2 ∨
       (U<L^2 ∧ f₁*(2*U^2) ≤ (1-f₁)*(L^2-U)^2))

open private correction_sixth from MMSFormal.PartA_TwoMarkedEntries.ConditionalBounds.LargeRootDiagonal in
private theorem boundary_maximum_fourth (f : ResidualFrame α n k M D F) (hk : 11 ≤ k)
    (hn : n=4*k+1)
    (hr : InRoot ((k:ℝ)/n) (1/(n:ℝ)) (3/2) (3/2)) :
    let u := branchParameters ((k:ℝ)/n) (1/(n:ℝ)) M D .maximumOnly
    let w := u.varianceFactor*powerSum f.y f.s 2
    average f.s (k-1) (fun T => (∑ i ∈ T,f.y i)^4) ≤ 3*w^2 := by
  let p : ℝ := k/n
  let t : ℝ := 1/n
  let u := branchParameters p t M D .maximumOnly
  have ht : 0 ≤ t := hr.t_lo
  have hp : 2/9 ≤ p := hr.p_lo
  have hp' : p ≤ 1/4 := hr.p_hi
  have h11 : 11*t ≤ p := hr.rank_floor
  have eq : 4*p+t=1 := by
    dsimp [p,t]; rw [hn]; push_cast; field_simp
  have hmin : 1/6≤u.h := by
    have h := correction_sixth (m:=1-2*t) (s:=p-t) ht (by linarith) (by linarith) (by linarith) (by linarith)
    simpa [u,branchParameters] using h
  have hmax : u.h≤u.varianceFactor := by
    have h := correction_le (m:=1-2*t) (s:=p-t) ht (by linarith) (by linarith)
    simpa [u,branchParameters] using h
  have v0 : 0 ≤ u.varianceFactor := by linarith
  have card := f.card_eq
  let ph := branchParameters_physical n k (by omega) (by omega) M D .maximumOnly
  have v : varianceCoeff f.s.card (k-1)=u.varianceFactor := by rw [card]; exact ph.2.1.symm
  have c : fourthCoeff f.s.card (k-1)=u.h := by rw [card]; exact ph.2.2.1.symm
  change _ ≤ 3*(u.varianceFactor*powerSum f.y f.s 2)^2
  rw [fourth_moment f.y f.s (k-1) (by omega) (by omega) f.centered,v,c]
  have h4 : 0 ≤ powerSum f.y f.s 4 := sum_nonneg fun _ _ => by positivity
  have hneg : u.varianceFactor*(1-6*u.h)*powerSum f.y f.s 4 ≤ 0 := by
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos v0 (by linarith)) h4
  nlinarith only [hneg,mul_nonneg (mul_nonneg v0 (sub_nonneg.mpr hmax)) (sq_nonneg (powerSum f.y f.s 2))]

set_option maxHeartbeats 1500000 in
private theorem boundary_first_cell (f : ResidualFrame α n k M D F)
    (hk : 11 ≤ k) (hn : n=4*k+1) (hMD : M ≤ D) (spare : ∃ a : α, a ∉ f.s)
    {a a' d f₀ f₁ : ℝ} (lo : a≤M) (hi : M≤a') (bottom : d≤D)
    (test : firstBoundaryTest a a' d f₀ f₁) : (k:ℝ)/n ≤ F := by
  let p : ℝ := k/n
  let t : ℝ := 1/n
  let u := branchParameters p t M D
  let B := fun j => branchProb f.s (k-Marks.count j) f.y (u j).mean
  let H := energy p t M D
  let m : ℝ := f.s.card
  let T := D-M
  let S := a^2+d^2
  let E := 16/3-S
  let U := 1-3*S/16
  let L := (77*a+23*d)/100
  let G := 45*(d-a')^2
  let w := (u .maximumOnly).varianceFactor*H
  let c := p*(1-p)/(1-t)
  have hr := inRoot_of_ranks (M:=3/2) (D:=3/2) hk (by omega : 4*k<n)
    (by omega) (by norm_num) (by norm_num)
  have ht : 0 ≤ t := hr.t_lo
  have hp : 2/9 ≤ p := hr.p_lo
  have hp' : p ≤ 1/4 := hr.p_hi
  have h11 : 11*t ≤ p := hr.rank_floor
  have h1 : 0<1-t := by linarith
  have h2 : 0<1-2*t := by linarith
  have h3 : 0<1-p := by linarith
  have hp0 : 0<p := by linarith
  have eq : 4*p+t=1 := by dsimp [p,t]; rw [hn]; push_cast; field_simp
  have hc : 3/16 ≤ c := by
    dsimp [c]
    apply (le_div_iff₀ h1).mpr
    nlinarith only [eq,mul_nonneg hp0.le (show 0≤1/4-p by linarith)]
  have hc0 : 0≤c := by linarith
  have reciprocal : c*((1-t)/(p*(1-p)))=1 := by dsimp [c]; field_simp
  have E0 : (1-t)/(p*(1-p)) ≤ 16/3 := by
    apply le_of_mul_le_mul_left (a:=c) _ (by linarith)
    linarith only [reciprocal,hc]
  have card := f.card_eq
  have hm : 43 ≤ m := by dsimp [m]; exact_mod_cast (show 43≤f.s.card by omega)
  have hm0 : 0<m := by linarith
  have hH : 0≤H := by rw [show H=powerSum f.y f.s 2 from f.norm_eq.symm]; exact sum_nonneg fun _ _ => sq_nonneg _
  have correction : 0≤(M-D)^2*t/(1-2*t) := by positivity
  change 0≤a ∧ 0≤d ∧ 0<L ∧ 0≤f₀ ∧ f₀≤1/4 ∧ 0≤f₁ ∧ f₁≤1 ∧
    4/3≤3*f₀+f₁ ∧ (f₀≤1547/10000 ∨ (a'<d ∧ 4*f₀*E≤(1-4*f₀)*G)) ∧
    (f₁*U≤(1-f₁)*L^2 ∨ (U<L^2 ∧ f₁*(2*U^2)≤(1-f₁)*(L^2-U)^2)) at test
  obtain ⟨ha,hd,Lpos,f0pos,f0max,f1pos,f1max,pass,t0,t1⟩ := test
  have cost : S ≤ M^2+D^2 := add_le_add (sq_le_sq' (by linarith) lo) (sq_le_sq' (by linarith) bottom)
  have hE : H ≤ E := by dsimp [H,E,energy]; linarith only [cost,correction,E0]
  have hratio : (u .maximumOnly).varianceFactor ≤ c := by
    have h := correction_le (m:=1) (s:=p) ht (by linarith) (by linarith)
    convert h using 1 <;> dsimp [u,branchParameters,c] <;> ring
  have hU : w ≤ U := by
    have h := mul_le_mul_of_nonneg_right hratio hH
    change w ≤ c*H at h
    dsimp [H,energy] at h
    dsimp [U]
    nlinarith only [h,reciprocal,mul_nonneg hc0 correction,
      mul_le_mul hc cost (show 0≤S by dsimp [S]; positivity) hc0]
  have ph (j : Marks) := branchParameters_physical n k (by omega) (by omega) M D j
  have b0 : f₀ ≤ B .neither := by
    rcases t0 with ht0|⟨sep,rate⟩
    · obtain ⟨cl,cu⟩ := diagonal_neither_coeff hr
      change 1/6 ≤ (u .neither).h at cl
      change (u .neither).h ≤ (u .neither).varianceFactor at cu
      rw [(ph .neither).2.2.1,←card] at cl
      rw [(ph .neither).2.2.1,(ph .neither).2.1,←card] at cu
      have shift : 0≤(u .neither).mean := by
        change 0 ≤ 0+(p-0*t)*(D-M)/(1-2*t)
        simp only [zero_mul,sub_zero,zero_add]
        exact div_nonneg (mul_nonneg hp0.le (sub_nonneg.mpr hMD)) h2.le
      exact ht0.trans (neither_probability _ _ _ (by change k-0≤_; omega) (by omega) f.centered shift cl cu)
    · have pad := boundary_neither f (by omega) hn hMD spare
      let X := (m+1)^2*T^2/m
      change (1-H/(H+X))/4 ≤ B .neither at pad
      have Y : (45:ℝ) ≤ (m+1)^2/m := (le_div_iff₀ hm0).mpr (by
        nlinarith only [mul_nonneg (show 0≤m-43 by linarith) hm0.le])
      have dlt : 0<d-a' := by linarith
      have tpos : 0<T := by dsimp [T]; linarith
      have Xpos : 0<X := by dsimp [X]; positivity
      have GX : G≤X := by
        dsimp [X,G]
        rw [←div_mul_eq_mul_div]
        exact mul_le_mul Y (sq_le_sq' (by dsimp [T]; linarith) (by dsimp [T]; linarith)) (sq_nonneg _) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hE (show 0≤4*f₀ by positivity)
      have hmul' := mul_le_mul_of_nonneg_left GX (show 0≤1-4*f₀ by linarith)
      apply le_trans _ pad
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
      have hden := add_pos_of_nonneg_of_pos hH Xpos
      have z : H/(H+X) ≤ 1-4*f₀ := (div_le_iff₀ hden).mpr (by nlinarith only [rate,hmul,hmul'])
      linarith only [z]
  have share : 23/100 ≤ (p-t)/(1-2*t) := (le_div_iff₀ h2).mpr (by linarith)
  have mL : L ≤ (u .maximumOnly).mean := by
    change (77*a+23*d)/100 ≤ M+(p-1*t)*(D-M)/(1-2*t)
    simp only [one_mul]
    rw [←div_mul_eq_mul_div]
    linarith only [lo,bottom,mul_le_mul_of_nonneg_right share (sub_nonneg.mpr hMD)]
  have md := Lpos.trans_le mL
  have xL := sq_le_sq' (by linarith : -(u .maximumOnly).mean ≤ L) mL
  have hw : w=varianceCoeff f.s.card (k-1)*powerSum f.y f.s 2 := by
    dsimp only [w,H]; rw [(ph .maximumOnly).2.1,card,f.norm_eq]; rfl
  have hl : k-1≤f.s.card := by omega
  have hsecond : average f.s (k-1) (fun I => (∑ i ∈ I,f.y i)^2)=w := by
    rw [hw]; exact second_moment _ _ _ (by omega) hl f.centered
  have w0 : 0≤w := hsecond ▸ average_nonneg fun _ _ => sq_nonneg _
  have b1 : f₁≤B .maximumOnly := by
    rcases t1 with hC|⟨gap,hC⟩
    · apply le_trans _ (Branch.cantelli_lower f.s (k-1) hl (fun I => ∑ i ∈ I,f.y i) md w0
          (first_moment _ _ _ (by omega) hl f.centered) hsecond)
      apply (le_div_iff₀ (add_pos_of_pos_of_nonneg (sq_pos_of_pos md) w0)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hU f1pos,hC,mul_le_mul_of_nonneg_left xL (sub_nonneg.mpr f1max)]
    · have g : w<(u .maximumOnly).mean^2 := by linarith
      have h4 := boundary_maximum_fourth f hk hn hr
      change _ ≤ 3*((u .maximumOnly).varianceFactor*powerSum f.y f.s 2)^2 at h4
      rw [f.norm_eq] at h4
      apply le_trans _ (squared_win f.s (k-1) hl (fun I => ∑ i∈I,f.y i) md g hsecond h4)
      apply (le_div_iff₀ (add_pos_of_pos_of_nonneg (sq_pos_of_pos (sub_pos.mpr g)) (by positivity))).mpr
      have s1 := sq_le_sq' (by linarith : -U ≤ w) hU
      have s2 := sq_le_sq' (by linarith : -((u .maximumOnly).mean^2-w) ≤ L^2-U)
        (by linarith : L^2-U ≤ (u .maximumOnly).mean^2-w)
      nlinarith only [hC,mul_le_mul_of_nonneg_left s1 f1pos,
        mul_le_mul_of_nonneg_left s2 (sub_nonneg.mpr f1max)]
  have masses (j : Marks) : 0≤(u j).mass := by
    cases j <;> apply div_nonneg _ h1.le <;> apply mul_nonneg <;> linarith
  have mass0 : (u .neither).mass = 3*(u .maximumOnly).mass := by
    change (1-p)*(1-p-t)/(1-t)=3*(p*(1-p)/(1-t))
    rw [←mul_div_assoc]
    congr 1
    linarith only [congrArg (fun x:ℝ => x*(1-p)) eq]
  have target : p ≤ (u .maximumOnly).mass*(4/3) := by
    change p ≤ p*(1-p)/(1-t)*(4/3)
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ h1).mpr
    nlinarith only [mul_nonneg hp0.le (show 0≤1/4-p by linarith),mul_nonneg hp0.le ht]
  have extra (j : Marks) : 0 ≤ (u j).mass*B j := mul_nonneg (masses _) (branchProb_nonneg ..)
  have need := mul_le_mul_of_nonneg_left pass (masses .maximumOnly)
  have y0 := mul_le_mul_of_nonneg_left b0 (masses .neither)
  rw [mass0] at y0
  rw [f.success_eq]
  change p≤(u .neither).mass*B .neither+(u .minimumOnly).mass*B .minimumOnly+
    (u .maximumOnly).mass*B .maximumOnly+(u .both).mass*B .both
  rw [mass0]
  linarith only [need,target,y0,mul_le_mul_of_nonneg_left b1 (masses .maximumOnly),extra .minimumOnly,extra .both]

/-- The entire first lower induction rectangle, including the divisibility
boundary. All five endpoint estimates use rational arithmetic. -/
theorem first_inductive_population (P : Population α n k) (ih : Smaller α n)
    (hM : 1≤P.M) (hM' : P.M≤5/4) (hD : 59/40≤P.D) : (k:ℝ)/n ≤ P.F := by
  have hk := P.rank
  have hn := P.four
  have hMD : P.M ≤ P.D := by linarith
  by_cases interior : 4*k+2≤n
  · exact upper_inductive_population P interior ih hM hMD
  have boundary : n=4*k+1 := by omega
  obtain ⟨f,_⟩ := residualFrame_supported P (by linarith)
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card (show f.s.card<P.s.card by rw [f.card_eq,P.size]; omega)
  have run := @boundary_first_cell α _ n k P.M P.D P.F f hk boundary hMD ⟨a,ha⟩
  by_cases c1 : P.M ≤ 21/20
  · exact @run _ _ _ (1975/10000) (7525/10000) hM c1 hD (by norm_num [firstBoundaryTest])
  by_cases c2 : P.M ≤ 11/10
  · exact @run _ _ _ (1887/10000) (7736/10000) (le_of_not_ge c1) c2 hD (by norm_num [firstBoundaryTest])
  by_cases c3 : P.M ≤ 57/50
  · exact @run _ _ _ (1804/10000) (8027/10000) (le_of_not_ge c2) c3 hD (by norm_num [firstBoundaryTest])
  by_cases c4 : P.M ≤ 59/50
  · exact @run _ _ _ (1695/10000) (8409/10000) (le_of_not_ge c3) c4 hD (by norm_num [firstBoundaryTest])
  exact @run _ _ _ (1547/10000) (8727/10000) (le_of_not_ge c4) hM' hD (by norm_num [firstBoundaryTest])

/-- The two outer portions of the second boundary rectangle use the same
fourth-moment comparison and the uniform no-mark bound. -/
theorem second_outer_inductive_population (P : Population α n k) (ih : Smaller α n)
    (hM : 5/4 ≤ P.M) (hMD : P.M ≤ P.D)
    (outer : 131/100 ≤ P.M ∨ 7/5 ≤ P.D) : (k:ℝ)/n ≤ P.F := by
  have hk := P.rank
  have hn := P.four
  by_cases interior : 4*k+2≤n
  · exact upper_inductive_population P interior ih (by linarith) hMD
  have boundary : n=4*k+1 := by omega
  obtain ⟨f,_⟩ := residualFrame_supported P (by linarith)
  obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card (show f.s.card<P.s.card by rw [f.card_eq,P.size]; omega)
  have run := @boundary_first_cell α _ n k P.M P.D P.F f hk boundary hMD ⟨a,ha⟩
  rcases outer with high|high
  · exact @run _ _ _ (1547/10000) (8791/10000) high (le_refl _) (high.trans hMD)
      (by norm_num [firstBoundaryTest])
  · exact @run _ _ _ (1547/10000) (8816/10000) hM (le_refl _) high
      (by norm_num [firstBoundaryTest])

end
end MMSFormal.Edition24
