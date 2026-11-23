import MMSFormal.PartA_TwoMarkedEntries.UpperRanges.TriangleChecks
import MMSFormal.PartA_TwoMarkedEntries.LowerRectangles.ProbabilityTransfer
import MMSFormal.PartA_TwoMarkedEntries.LowerRectangles.ConditionalMoments
import MMSFormal.PartA_TwoMarkedEntries.Induction.PaddingInduction
import MMSFormal.Part04LargeEntries.NegativeOmission

namespace MMSFormal.Edition24.TwoUpper
open Finset MMS MMS.Sampling MMS37 MMS37.Population Second
open MMSFormal.Certificates.LargeRoot
noncomputable section

variable {α : Type*} [DecidableEq α] {n k : ℕ} {M D F : ℝ}

private theorem mass_bound (f : ResidualFrame α n k M D F) {p t f₀ f₁ : ℝ}
    (ep : p=(k:ℝ)/n) (et : t=1/(n:ℝ)) (hp : 1/5≤p) (hp' : p≤2/9) (ht : 0≤t) (ht' : t≤1/32)
    (coef : let u := branchParameters p t M D
      p ≤ (u .neither).mass*f₀+(u .maximumOnly).mass*f₁)
    (zero : f₀ ≤ branchProb f.s (k-Marks.neither.count) f.y (branchParameters p t M D .neither).mean)
    (one : f₁ ≤ branchProb f.s (k-Marks.maximumOnly.count) f.y (branchParameters p t M D .maximumOnly).mean) :
    p ≤ F := by
  let u := branchParameters p t M D
  let B := fun j => branchProb f.s (k-Marks.count j) f.y (u j).mean
  have masses (j : Marks) : 0 ≤ (u j).mass := by
    cases j <;> apply div_nonneg _ (by linarith) <;> apply mul_nonneg <;> linarith
  have rest (j : Marks) : 0 ≤ (u j).mass*B j := mul_nonneg (masses _) (branchProb_nonneg ..)
  rw [f.success_eq,←ep,←et]
  change p ≤ (u .neither).mass*B .neither + (u .minimumOnly).mass*B .minimumOnly +
    (u .maximumOnly).mass*B .maximumOnly + (u .both).mass*B .both
  exact le_trans coef (by
    linarith only [mul_le_mul_of_nonneg_left zero (masses .neither),
      mul_le_mul_of_nonneg_left one (masses .maximumOnly),rest .minimumOnly,rest .both])

theorem maxmean {p t M D : ℝ} (hp : 1/5≤p) (hp' : p≤2/9) (ht : 0≤t) (ht' : t≤1/32)
    (m0 : 0<M) (d0 : 0<D) : 0 < (branchParameters p t M D .maximumOnly).mean := by
  let a := (p-t)/(1-2*t)
  have a0 : 0 ≤ a := div_nonneg (by linarith) (by linarith)
  have a1 : a < 1 := (div_lt_iff₀ (by linarith : (0:ℝ)<1-2*t)).mpr (by linarith)
  have eq : (branchParameters p t M D .maximumOnly).mean = (1-a)*M+a*D := by
    dsimp [a,branchParameters]; ring
  rw [eq]
  exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) m0) (mul_nonneg a0 d0.le)

private theorem triangle_frame (f : ResidualFrame α n k M D F) (hk : 4≤k) (hn : 4*k<n)
    (hp : 1/5≤(k:ℝ)/n) (hp' : (k:ℝ)/n≤2/9) (ht : 1/(n:ℝ)≤1/32)
    (dm : D≤M) (dlo : 31/20≤D) (mhi : M≤8/5) : (k:ℝ)/n ≤ F := by
  let p : ℝ := k/n
  let t : ℝ := 1/n
  have tp : 0≤t := by dsimp [t]; positivity
  have now (i : Fin 7) : 0 ≤ (triangleTest i).poly (Rat.cast : ℚ→ℝ) p t M D := by
    have ok := Second.valid (triangle_checked i) (p:=p) (t:=t) (M:=M) (D:=M-D)
      (by norm_num [triangle]; exact ⟨hp,hp'⟩) (by norm_num [triangle]; exact ⟨tp,ht⟩)
      (by norm_num [triangle]; constructor <;> linarith)
      (by norm_num [triangle]; constructor <;> linarith)
    simpa only [Check.onChart,Bool.false_eq_true,if_false,if_true,sub_sub_cancel] using ok
  have h0 := Second.caps (M:=M) (D:=D) (p:=p) .neither (7/2) tp ht (now 0) (now 1)
  have h1 := Second.caps (M:=M) (D:=D) (p:=p) .maximumOnly 4 tp ht (now 3) (now 4)
  have std0 := Second.standard (M:=M) (D:=D) (p:=p) .neither (by decide) ((1/20)^2) true
    (by linarith) (by linarith) tp ht (now 2)
  have std1 := Second.standard (M:=M) (D:=D) (p:=p) .maximumOnly (by decide) 9 false
    (by linarith) (by linarith) tp ht (now 5)
  let r0 := frame_moments f hk hn .neither h0
  let r1 := frame_moments f hk hn .maximumOnly h1
  have mpos := maxmean hp hp' tp ht (by linarith : 0<M) (by linarith : 0<D)
  apply mass_bound f (p:=p) (t:=t) (f₀:=23/200) (f₁:=19/20) rfl rfl hp hp' tp ht
  · have sc := Second.score (M:=M) (D:=D) (p:=p) (23/200) (19/20) (some 0) tp ht (now 6)
    norm_num at sc; exact sc
  · apply negative_moments r0 (t:=1/20) (by norm_num) (by norm_num) _ _ (by norm_num)
    · simpa only [if_true,Rat.cast_pow,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using std0
    · norm_num
  · apply positive_moments r1 mpos (z:=9) (by norm_num) _ _ (by norm_num)
    · simpa only [Bool.false_eq_true,if_false,Rat.cast_ofNat] using std1
    · norm_num

theorem above_frame (f : ResidualFrame α n k M D F) (hk : 4≤k) (hn : 4*k<n)
    (hp : 1/5≤(k:ℝ)/n) (hp' : (k:ℝ)/n≤2/9) (ht : 1/(n:ℝ)≤1/32)
    (smaller : Star α (n-2) k)
    (md : M≤D) (mlo : 11/10≤M) (mhi : M≤8/5) (dlo : 3/2≤D) (dhi : D≤19/10) :
    (k:ℝ)/n ≤ F := by
  let p : ℝ := k/n
  let t : ℝ := 1/n
  let u := branchParameters p t M D
  have tp : 0≤t := by dsimp [t]; positivity
  have now (i : Fin 2) : 0 ≤ (upperTest i).poly (Rat.cast : ℚ→ℝ) p t M D := by
    exact Second.valid (upper_checked i) (p:=p) (t:=t) (M:=M) (D:=D)
      (by norm_num [upperBox]; exact ⟨hp,hp'⟩) (by norm_num [upperBox]; exact ⟨tp,ht⟩)
      (by norm_num [upperBox]; exact ⟨mlo,mhi⟩) (by norm_num [upperBox]; exact ⟨dlo,dhi⟩)
  apply mass_bound f (p:=p) (t:=t) (f₀:=1/5) (f₁:=2/3) rfl rfl hp hp' tp ht
  · have sc := Second.score (M:=M) (D:=D) (p:=p) (1/5) (2/3) (some 0) tp ht (now 1)
    norm_num at sc; exact sc
  · have card := f.card_eq
    have npos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have sPos : (0:ℝ)<f.s.card := by exact_mod_cast (show 0<f.s.card by omega)
    have gain : (k:ℝ)/n ≤ k/f.s.card := by
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) sPos
      exact_mod_cast (show f.s.card ≤ n by omega)
    apply (hp.trans gain).trans
    apply branchProb_of_star_of_mean _ _ _ _ (card ▸ smaller) (by omega) (by omega)
    rw [f.centered,mul_zero,zero_div,add_zero]
    change 0 ≤ 0+(p-0*t)*(D-M)/(1-2*t)
    simp only [zero_mul,sub_zero,zero_add]
    exact div_nonneg (mul_nonneg (by dsimp [p]; positivity) (sub_nonneg.mpr md)) (by change 0≤1-2*t; linarith)
  · let j := k-Marks.maximumOnly.count
    have card := f.card_eq
    have hj : j≤f.s.card := by dsimp [j,Marks.count]; omega
    let Y := fun I : Finset α => ∑ i ∈ I,f.y i
    let w := (u .maximumOnly).varianceFactor * energy p t M D
    have ph := branchParameters_physical n k (by omega) (by omega) M D .maximumOnly
    have var : average f.s j (fun I => Y I^2) = w := by
      rw [second_moment f.y f.s j (by omega) hj f.centered]
      dsimp only [w,u,j,p,t]; rw [ph.2.1,←card,←f.norm_eq]
    have w0 : 0≤w := var ▸ average_nonneg (fun _ _ => sq_nonneg _)
    have mpos := maxmean hp hp' tp ht (by linarith : 0<M) (by linarith : 0<D)
    have std := Second.standard (M:=M) (D:=D) (p:=p) .maximumOnly (by decide) 2 false
      (by linarith) (by linarith) tp ht (now 0)
    change (2:ℚ)*w≤(u .maximumOnly).mean^2 at std
    have cant := Branch.cantelli_lower f.s j hj Y mpos w0 (first_moment _ _ _ (by omega) hj f.centered) var
    apply le_trans _ cant
    apply (le_div_iff₀ (add_pos_of_pos_of_nonneg (sq_pos_of_pos mpos) w0)).mpr
    norm_num at std; linarith only [std]

/-- The whole high-D rectangle, including the narrow portion with D<M. -/
theorem highD_population (P : TwoMark.Population α n k) (hk : 8≤k)
    (low : 9*k≤2*n) (high : n≤5*k) (ih : Smaller α n)
    (mlo : 11/10≤P.M) (mhi : P.M≤8/5) (dlo : 31/20≤P.D) : (k:ℝ)/n ≤ P.F := by
  by_cases far : 19/10≤P.D
  · exact OneMark.negative_strip P high (by linarith)
  obtain ⟨f,-⟩ := twoMarkFrame P (by linarith)
  have hn := P.four
  have npos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hp : 1/5≤(k:ℝ)/n := (le_div_iff₀ npos).mpr (by linarith [show (n:ℝ)≤5*k by exact_mod_cast high])
  have hp' : (k:ℝ)/n≤2/9 := (div_le_iff₀ npos).mpr (by linarith [show 9*(k:ℝ)≤2*n by exact_mod_cast low])
  have ht : 1/(n:ℝ)≤1/32 := (div_le_iff₀ npos).mpr (by linarith [show (32:ℝ)≤n by exact_mod_cast (show 32≤n by omega)])
  rcases le_total P.M P.D with le|le
  · exact above_frame f (by omega) hn hp hp' ht (ih (by omega) (by omega) (by omega))
      le mlo mhi (by linarith) (le_of_not_ge far)
  · exact triangle_frame f (by omega) hn hp hp' ht le dlo mhi

end
end MMSFormal.Edition24.TwoUpper
