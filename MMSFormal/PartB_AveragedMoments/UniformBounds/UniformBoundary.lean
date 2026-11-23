import MMSFormal.PartB_AveragedMoments.UniformBounds.UniformInterior
import MMSFormal.PartA_TwoMarkedEntries.Induction.PaddingBoundary

namespace MMSFormal.Edition24
open Finset MMS MMS.Sampling MMS37 MMS37.Population
open MMSFormal.Certificates.LargeRoot MMSFormal.LowerBand
noncomputable section
variable {α : Type*} [DecidableEq α] {n k : ℕ} {M D F : ℝ}

/-- A scalar endpoint test for 0.70 ≤ M ≤ 1 at n=4k+1. The padding loss is
bounded by E/[m(d−a')²], retaining its dependence on the residual size. -/
private def test (a a' d : ℝ) : Prop :=
  let E := 16/3-a^2-d^2
  let U := 1-3*(a^2+d^2)/16
  let L := (77*a+23*d)/100
  let f := L^2/(U+L^2)
  let h := E/(d-a')^2
  0 ≤ a ∧ 0 ≤ d ∧ a' < d ∧ 0 ≤ E ∧ 0 ≤ U ∧ 0 < L ∧
    7/12 ≤ f ∧ 3*h/4-86/51 ≤ 43*(f-7/12)

set_option maxHeartbeats 1800000 in
private theorem cell (f : ResidualFrame α n k M D F)
    (hk : 11 ≤ k) (hn : n=4*k+1) (hMD : M ≤ D) (spare : ∃ a : α, a ∉ f.s)
    {a a' d : ℝ} (lo : a≤M) (hi : M≤a') (bottom : d≤D) (ok : test a a' d) : (k:ℝ)/n ≤ F := by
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
  let g := (d-a')^2
  let h := E/g
  let f₁ := L^2/(U+L^2)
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
  change 0 ≤ a ∧ 0 ≤ d ∧ a' < d ∧ 0 ≤ 16/3-a^2-d^2 ∧ 0 ≤ U ∧ 0<L ∧ _ at ok
  obtain ⟨ha,hd,sep,Epos,Upos,Lpos,fpos,tested⟩ := ok
  change 7/12 ≤ f₁ at fpos
  have Eeq : 16/3-a^2-d^2=E := by dsimp [E,S]; ring
  rw [Eeq] at Epos
  change 3*((16/3-a^2-d^2)/g)/4 - 86/51 ≤ 43*(f₁-7/12) at tested
  rw [Eeq] at tested
  change 3*h/4-86/51 ≤ 43*(f₁-7/12) at tested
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
  have gpos : 0<g := sq_pos_of_pos (sub_pos.mpr sep)
  have b0 : (1-h/m)/4 ≤ B .neither := by
    let X := (m+1)^2*T^2/m
    have GX : m*g ≤ X := by
      have y : m ≤ (m+1)^2/m := (le_div_iff₀ hm0).mpr (by nlinarith)
      dsimp [X]; rw [←div_mul_eq_mul_div]
      exact mul_le_mul y (sq_le_sq' (by dsimp [T]; linarith) (by dsimp [T]; linarith))
        gpos.le ((le_trans hm0.le y))
    have X0 := (mul_pos hm0 gpos).trans_le GX
    have e1 : H*(g*m) ≤ E*(H+X) := by
      have e2 := mul_le_mul hE (show g*m ≤ H+X by linarith) (mul_nonneg gpos.le hm0.le) Epos
      linarith only [e2]
    have frac : H/(H+X) ≤ h/m := by
      dsimp only [h]; rw [div_div]
      exact (div_le_div_iff₀ (add_pos_of_nonneg_of_pos hH X0) (mul_pos gpos hm0)).mpr e1
    have pad := boundary_neither f (by omega) hn hMD spare
    change (1-H/(H+X))/4 ≤ B .neither at pad
    linarith only [pad,frac]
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
  have f1max : f₁ ≤ 1 := (div_le_one (add_pos_of_nonneg_of_pos Upos (sq_pos_of_pos Lpos))).mpr (by linarith)
  have fpositive : 0≤f₁ := by linarith
  have idf : f₁*(U+L^2)=L^2 := div_mul_cancel₀ _ (add_pos_of_nonneg_of_pos Upos (sq_pos_of_pos Lpos)).ne'
  have b1 : f₁≤B .maximumOnly := by
    apply le_trans _ (Branch.cantelli_lower f.s (k-1) hl (fun I => ∑ i ∈ I,f.y i) md w0
          (first_moment _ _ _ (by omega) hl f.centered) hsecond)
    apply (le_div_iff₀ (add_pos_of_pos_of_nonneg (sq_pos_of_pos md) w0)).mpr
    nlinarith only [idf,mul_le_mul_of_nonneg_left hU fpositive,
      mul_le_mul_of_nonneg_left xL (sub_nonneg.mpr f1max)]
  have masses (j : Marks) : 0≤(u j).mass := by
    cases j <;> apply div_nonneg _ h1.le <;> apply mul_nonneg <;> linarith
  have mass0 : (u .neither).mass = 3*(u .maximumOnly).mass := by
    change (1-p)*(1-p-t)/(1-t)=3*(p*(1-p)/(1-t))
    rw [←mul_div_assoc]
    congr 1
    linarith only [congrArg (fun x:ℝ => x*(1-p)) eq]
  have gap : 86/51 ≤ (4/3-(1-t)/(1-p))*m := by
    have mEq : m=4*(k:ℝ)-1 := by
      dsimp [m]; rw [card,hn,Nat.cast_sub (by omega : 2≤4*k+1)]
      push_cast; ring
    have k0 : (11:ℝ) ≤ k := by exact_mod_cast hk
    have kn : (0:ℝ)<4*k+1 := by linarith
    have ratio : (1-t)/(1-p)=4*(k:ℝ)/(3*k+1) := by
      dsimp [p,t]; rw [hn]; push_cast
      field_simp [kn.ne',show (3:ℝ)*k+1≠0 by linarith]
      ring_nf
      field_simp [show (1:ℝ)+(k:ℝ)*3≠0 by positivity]
      <;> ring
    rw [ratio,mEq]
    have ne := (show (0:ℝ)<3*k+1 by linarith).ne'
    have e : (4/3-4*(k:ℝ)/(3*k+1))*(4*k-1) = (4*(4*k-1))/(3*(3*k+1)) := by field_simp [ne]; ring
    rw [e]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith
  have meets : (1-t)/(1-p) ≤ 3*((1-h/m)/4)+f₁ := by
    have scale := mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr fpos)
    apply (mul_le_mul_iff_left₀ hm0).mp
    have split : (3*((1-h/m)/4)+f₁)*m=(3/4+f₁)*m-3*h/4 := by field_simp [hm0.ne']; ring
    rw [split]
    linarith only [tested,gap,scale]
  have target : (u .maximumOnly).mass*((1-t)/(1-p))=p := by
    change p*(1-p)/(1-t)*((1-t)/(1-p))=p
    field_simp
  have extra (j : Marks) : 0 ≤ (u j).mass*B j := mul_nonneg (masses _) (branchProb_nonneg ..)
  have need := mul_le_mul_of_nonneg_left meets (masses .maximumOnly)
  rw [target] at need
  have y0 := mul_le_mul_of_nonneg_left b0 (masses .neither)
  rw [mass0] at y0
  rw [f.success_eq]
  change p≤(u .neither).mass*B .neither+(u .minimumOnly).mass*B .minimumOnly+
    (u .maximumOnly).mass*B .maximumOnly+(u .both).mass*B .both
  rw [mass0]
  linarith only [need,y0,mul_le_mul_of_nonneg_left b1 (masses .maximumOnly),extra .minimumOnly,extra .both]

theorem uniform_lower_boundary (P : Population α n k) (hn : n=4*k+1) (ih : Smaller α n)
    (hM : 7/10 ≤ P.M) (hhi : P.M ≤ 5/4) (hD : 3/2 ≤ P.D) : (k:ℝ)/n ≤ P.F := by
  by_cases big : 1 ≤ P.M
  · exact first_inductive_population P ih big hhi (by linarith)
  obtain ⟨f,_⟩ := residualFrame_supported P (by linarith)
  have spare : ∃ i : α, i ∉ f.s := by
    classical
    by_contra! no
    have hle := Finset.card_le_card (show P.s ⊆ f.s by intro x _; exact no x)
    rw [P.size,f.card_eq] at hle
    omega
  have start := @cell _ _ _ _ _ _ _ f P.rank hn (by linarith : P.M ≤ P.D) spare
  rcases le_total P.M (451/640) with high | low0
  · exact start hM high hD (by norm_num [test])
  rcases le_total P.M (227/320) with high | low1
  · exact start low0 high hD (by norm_num [test])
  rcases le_total P.M (23/32) with high | low2
  · exact start low1 high hD (by norm_num [test])
  rcases le_total P.M (59/80) with high | low3
  · exact start low2 high hD (by norm_num [test])
  rcases le_total P.M (31/40) with high | low4
  · exact start low3 high hD (by norm_num [test])
  rcases le_total P.M (17/20) with high | low5
  · exact start low4 high hD (by norm_num [test])
  rcases le_total P.M (37/40) with high | low6
  · exact start low5 high hD (by norm_num [test])
  exact start low6 (show P.M ≤ 1 by linarith) hD (by norm_num [test])

end
end MMSFormal.Edition24
