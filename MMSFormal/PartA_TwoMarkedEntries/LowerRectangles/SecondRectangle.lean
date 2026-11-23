import MMSFormal.PartA_TwoMarkedEntries.LowerRectangles.SecondRows
import MMSFormal.PartA_TwoMarkedEntries.LowerRectangles.ConditionalMoments
import MMSFormal.PartA_TwoMarkedEntries.LowerRectangles.ProbabilityTransfer

namespace MMSFormal.Edition24.Second
open Finset MMS MMS.Sampling MMS37 MMS37.Population
open MMSFormal.Certificates.LargeRoot MMSFormal.LowerBand
open MMSFormal.TwoMark (Box)
noncomputable section
variable {α : Type*} [DecidableEq α] {n k : ℕ} {M D F : ℝ}

def Row.Contains (r : Row) (p t M D : ℝ) : Prop :=
  let x := if r.boundary then 0 else p
  let z := if r.boundary then D else M-D
  ((r.l:ℝ)≤x ∧ x≤r.u) ∧ ((r.tlo:ℝ)≤t ∧ t≤r.thi) ∧
    ((r.mlo:ℝ)≤M ∧ M≤r.mhi) ∧ ((r.dlo:ℝ)≤D ∧ D≤r.dhi) ∧
    ((r.neglo:ℝ)≤z ∧ z≤r.neghi)

set_option maxHeartbeats 700000 in
theorem certified_row (r : Row) (checked : ∀ j, r.check j=true) (arith : r.Arithmetic) (P : Population α n k) (f : ResidualFrame α n k P.M P.D P.F)
    (ih : Smaller α n) (hM : 5/4≤P.M) (hD : 1≤P.D)
    (inside : r.Contains ((k:ℝ)/n) (1/(n:ℝ)) P.M P.D)
    (side : if r.boundary then n=4*k+1 ∧ P.M≤P.D else P.D≤P.M) : (k:ℝ)/n ≤ P.F := by
  let p : ℝ := k/n
  let t : ℝ := 1/n
  let u := branchParameters p t P.M P.D
  let B := fun j => branchProb f.s (k-Marks.count j) f.y (u j).mean
  let H := energy p t P.M P.D
  let x := if r.boundary then (0:ℝ) else p
  let z := if r.boundary then P.D else P.M-P.D
  let J : Marks := if r.boundary then .both else .neither
  have jc : J.count = r.j := by cases b : r.boundary <;> simp [J,Row.j,b,Marks.count]
  have ja : J ≠ .minimumOnly := by cases b : r.boundary <;> simp [J,b]
  have hk := P.rank
  have hn := P.four
  have hr := inRoot_of_ranks (M:=3/2) (D:=3/2) hk hn P.density (by norm_num) (by norm_num)
  have hp : 2/9 ≤ p := hr.p_lo
  have hp' : p≤1/4 := hr.p_hi
  have ht : 0≤t := hr.t_lo
  have h11 : 11*t≤p := hr.rank_floor
  have ht' : t≤1/32 := by linarith
  have hp0 : 0<p := by linarith
  have hp1 : p<1 := by linarith
  have hden : 0<1-t := by linarith
  have cP : (if r.boundary then (1-t)*(↑(1/4:ℚ):ℝ) else x) = p := by
    cases b : r.boundary with
    | false => simp [x,b]
    | true =>
      have sizes : n=4*k+1 ∧ P.M≤P.D := by simpa only [b,if_true] using side
      norm_num
      dsimp [p,t]; rw [sizes.1]; push_cast; field_simp; ring
  obtain ⟨px,tt,mm,dd,zz⟩ := inside
  have cc : (if !r.boundary then P.M-z else z)=P.D := by cases b : r.boundary <;> simp [z,b]
  have pos (test : Check) (pass : Checked r.box r.boundary false test=true) :
      0 ≤ test.poly (Rat.cast : ℚ→ℝ) p t P.M P.D := by
    have h := valid pass px tt mm dd
    change 0≤test.poly _ (if r.boundary then (1-t)*(↑(1/4:ℚ):ℝ) else x) t P.M P.D at h
    rwa [cP] at h
  have neg (test : Check) (pass : Checked r.negbox r.boundary (!r.boundary) test=true) :
      0 ≤ test.poly (Rat.cast : ℚ→ℝ) p t P.M P.D := by
    have h := valid pass px tt mm zz
    change 0≤test.poly _ (if r.boundary then (1-t)*(↑(1/4:ℚ):ℝ) else x) t P.M
      (if !r.boundary then P.M-z else z) at h
    rwa [cP,cc] at h
  have c₀ := caps (p:=p) (t:=t) (M:=P.M) (D:=P.D) J r.B ht ht'
    (jc ▸ pos _ (checked 2)) (jc ▸ pos _ (checked 3))
  have c₁ := caps (p:=p) (t:=t) (M:=P.M) (D:=P.D) .maximumOnly r.B1 ht ht'
    (pos _ (checked 4)) (pos _ (checked 5))
  have m0 := frame_moments f (by omega) hn J c₀
  have m1 := frame_moments f (by omega) hn .maximumOnly c₁
  have std0 := standard (p:=p) (t:=t) (M:=P.M) (D:=P.D) J ja (r.s^2) true hp0 hp1 ht ht'
    (jc ▸ neg _ (checked 0))
  have std1 := standard (p:=p) (t:=t) (M:=P.M) (D:=P.D) .maximumOnly (by decide) r.z1 false hp0 hp1 ht ht'
    (pos _ (checked 1))
  obtain ⟨hs,hs',hz,_,f1max,fnmax,p1check,pncheck,base0⟩ := arith
  have nbound : (r.negScore:ℝ)≤B J :=
    negative_moments m0 hs hs' (by simpa only [if_true,Rat.cast_pow] using std0) pncheck fnmax
  have md : 0<(u .maximumOnly).mean := by
    let a := (p-t)/(1-2*t)
    have a0 : 0≤a := div_nonneg (by linarith) (by linarith)
    have a1 : a≤1 := (div_le_one (by linarith : 0<1-2*t)).mpr (by linarith)
    change 0<P.M+(p-1*t)*(P.D-P.M)/(1-2*t)
    rw [one_mul,←div_mul_eq_mul_div]
    change 0<P.M+a*(P.D-P.M)
    nlinarith only [mul_le_mul_of_nonneg_left hM (sub_nonneg.mpr a1),mul_le_mul_of_nonneg_left hD a0,a0,a1]
  have obound : (r.f₁:ℝ)≤B .maximumOnly := positive_moments m1 md hz std1 p1check f1max
  have mass (j : Marks) : 0≤(u j).mass := by
    cases j <;> apply div_nonneg _ hden.le <;> apply mul_nonneg <;> linarith
  let both := r.both.elim ((p-2*t)/(1-2*t)) (Rat.cast : ℚ→ℝ)
  have target : p ≤ (u .neither).mass*r.f₀+(u .maximumOnly).mass*r.f₁+(u .both).mass*both :=
    score (p:=p) (t:=t) (M:=P.M) (D:=P.D) r.f₀ r.f₁ r.both ht ht' (pos _ (checked 6))
  have pair : (r.f₀:ℝ)≤B .neither ∧ both≤B .both := by
    cases b : r.boundary with
    | false =>
      have dm : P.D≤P.M := by simpa only [b,Bool.false_eq_true,if_false] using side
      have ib := both_inductive_frame (by omega) hn f ih dm
      have card := f.card_eq
      have npos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
      have frac : (p-2*t)/(1-2*t)=((k-2:ℕ):ℝ)/f.s.card := by
        rw [card,Nat.cast_sub (by omega : 2≤k),Nat.cast_sub (by omega : 2≤n),Nat.cast_ofNat]
        dsimp [p,t]
        rw [show 1-2*(1/(n:ℝ))=((n:ℝ)-2)/n by field_simp,
          show (k:ℝ)/n-2*(1/(n:ℝ))=((k:ℝ)-2)/n by ring]
        exact div_div_div_cancel_right₀ npos.ne' _ _
      exact ⟨by simpa only [J,Row.negScore,b,Bool.false_eq_true,if_false] using nbound,
        by simpa only [both,Row.both,b,Bool.false_eq_true,if_false,frac] using ib⟩
    | true =>
      have md : n=4*k+1 ∧ P.M≤P.D := by simpa only [b,if_true] using side
      obtain ⟨cl,cu⟩ := diagonal_neither_coeff hr
      change 1/6 ≤ (u .neither).h at cl
      change (u .neither).h ≤ (u .neither).varianceFactor at cu
      have card := f.card_eq
      have ph := branchParameters_physical n k (by omega) (by omega) P.M P.D .neither
      rw [ph.2.2.1,←card] at cl
      rw [ph.2.2.1,ph.2.1,←card] at cu
      have shift : 0≤(u .neither).mean := by
        change 0≤0+(p-0*t)*(P.D-P.M)/(1-2*t)
        simp only [zero_mul,sub_zero,zero_add]
        exact div_nonneg (mul_nonneg hp0.le (sub_nonneg.mpr md.2)) (by linarith)
      exact ⟨(base0 b).trans (neither_probability _ _ _ (by change k-0≤_; omega) (by omega) f.centered shift cl cu),
        by simpa only [J,Row.negScore,both,Row.both,b,if_true] using nbound⟩
  rw [f.success_eq]
  change p≤(u .neither).mass*B .neither+(u .minimumOnly).mass*B .minimumOnly+
    (u .maximumOnly).mass*B .maximumOnly+(u .both).mass*B .both
  linarith only [target,mul_le_mul_of_nonneg_left pair.1 (mass .neither),
    mul_le_mul_of_nonneg_left pair.2 (mass .both),mul_le_mul_of_nonneg_left obound (mass .maximumOnly),
    mul_nonneg (mass .minimumOnly) (branchProb_nonneg f.s (k-Marks.minimumOnly.count) f.y (u .minimumOnly).mean)]

set_option maxHeartbeats 900000 in
/-- The second rectangle in Appendix A, including both sides of the diagonal
and every size at the boundary 4k+1. -/
theorem second_inductive_population (P : Population α n k) (ih : Smaller α n)
    (hM : 5/4≤P.M) (hM' : P.M≤3/2) (hD : 13/10≤P.D) : (k:ℝ)/n ≤ P.F := by
  obtain ⟨f,_⟩ := residualFrame_supported P (by linarith)
  have hk := P.rank
  have hn := P.four
  have hden := P.density
  let p : ℝ := k/n
  let t : ℝ := 1/n
  have hr := inRoot_of_ranks (M:=3/2) (D:=3/2) hk hn hden (by norm_num) (by norm_num)
  have hp : 2/9≤p := hr.p_lo
  have hp' : p≤1/4 := hr.p_hi
  have ht : 0≤t := hr.t_lo
  have h11 : 11*t≤p := hr.rank_floor
  have run (i : Fin 8) (B : (rows i).Contains p t P.M P.D)
      (side : if (rows i).boundary then n=4*k+1 ∧ P.M≤P.D else P.D≤P.M) :=
    certified_row (rows i) (row_checked i) (row_arith i) P f ih hM (by linarith) B side
  by_cases md : P.M≤P.D
  · by_cases interior : 4*k+2≤n
    · exact upper_inductive_population P interior ih (by linarith) md
    have boundary : n=4*k+1 := by omega
    by_cases outer : 131/100≤P.M ∨ 7/5≤P.D
    · exact second_outer_inductive_population P ih hM md outer
    push_neg at outer
    have npos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have N45 : (45:ℝ)≤n := by exact_mod_cast (show 45≤n by omega)
    have t45 : t≤1/45 := (div_le_div_iff₀ npos (by norm_num)).mpr (by linarith)
    by_cases d₁ : P.D≤33/25
    · by_cases k₁ : k≤13
      · have N53 : (n:ℝ)≤53 := by exact_mod_cast (show n≤53 by omega)
        have t53 : 1/53≤t := (div_le_div_iff₀ (by norm_num) npos).mpr (by linarith)
        apply run 4 _ ⟨boundary,md⟩
        norm_num [Row.Contains,rows]
        repeat' apply And.intro
        all_goals linarith only [t53,t45,hM,outer.1,hD,d₁]
      · have N57 : (57:ℝ)≤n := by exact_mod_cast (show 57≤n by omega)
        have t57 : t≤1/57 := (div_le_div_iff₀ npos (by norm_num)).mpr (by linarith)
        apply run 5 _ ⟨boundary,md⟩
        norm_num [Row.Contains,rows]
        repeat' apply And.intro
        all_goals linarith only [ht,t57,hM,outer.1,hD,d₁]
    · by_cases d₂ : P.D≤27/20
      · apply run 6 _ ⟨boundary,md⟩
        norm_num [Row.Contains,rows]
        repeat' apply And.intro
        all_goals linarith only [ht,t45,hM,outer.1,d₁,d₂]
      · apply run 7 _ ⟨boundary,md⟩
        norm_num [Row.Contains,rows]
        repeat' apply And.intro
        all_goals linarith only [ht,t45,hM,outer.1,d₂,outer.2]
  · have dm : P.D≤P.M := le_of_not_ge md
    by_cases splitp : p≤6/25
    · by_cases gap : P.M-P.D≤1/10
      · apply run 0 _ dm
        norm_num [Row.Contains,rows]
        repeat' apply And.intro
        all_goals linarith only [hp,splitp,ht,h11,hM',hD,dm,gap]
      · apply run 1 _ dm
        norm_num [Row.Contains,rows]
        repeat' apply And.intro
        all_goals linarith only [hp,splitp,ht,h11,hM',hD,dm,gap]
    · by_cases gap : P.M-P.D≤1/10
      · apply run 2 _ dm
        norm_num [Row.Contains,rows]
        repeat' apply And.intro
        all_goals linarith only [hp',splitp,ht,h11,hM',hD,dm,gap]
      · apply run 3 _ dm
        norm_num [Row.Contains,rows]
        repeat' apply And.intro
        all_goals linarith only [hp',splitp,ht,h11,hM',hD,dm,gap]

end
end MMSFormal.Edition24.Second
