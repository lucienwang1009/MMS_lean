import MMSFormal.PartC_ExactVerification.TwoMark.TwoMarkCell

namespace MMSFormal.TwoMark.Fixed
open MMSFormal.Certificates MMSFormal.Certificates.SignPolynomial
open MMSFormal.Certificates.LargeRoot MMSFormal.Certificates.LowerFour MMS37.Branch

/-- At fixed sampling parameters these coefficients of each shifted residual are rational. -/
structure Slice where
  mass : ℚ
  frac : ℚ
  varFactor : ℚ
  fourth : ℚ
  skew : ℚ

def slice (p t : ℚ) (j : Marks) : Slice :=
  let V := 1-2*t
  let s := p-(j.count:ℚ)*t
  let r := V-s
  let mass := match j with
    | .neither => (1-p)*(1-p-t)/(1-t) | .both => p*(p-t)/(1-t) | _ => p*(1-p)/(1-t)
  ⟨mass,s/V,s*r/(V*(V-t)),(s-t)*(r-t)/((V-2*t)*(V-3*t)),(r-s)/(V-2*t)⟩

def cutoff (p t : ℚ) (j : Marks) := max 0 (1-6*(slice p t j).fourth)

def fixedEnergy (p t : ℚ) (M D : Expr) : Expr :=
  rational ((1-t)/(p*(1-p))) - M^2 - D^2 - (M-D)^2*rational (t/(1-2*t))

def expression (p t e : ℚ) (M D : Expr) (row : WitnessRow) : Expr :=
  let H := fixedEnergy p t M D
  let term := fun j =>
    let a := slice p t j
    let q := (witnessCoeffs (row.get j)).map rational
    let shift := match j with
      | .neither => 0 | .minimumOnly => -D | .maximumOnly => M | .both => M-D
    let m := shift+rational a.frac*(D-M)
    let w := rational a.varFactor*H
    let sk := rational (a.skew*e)*w
    let fourth := rational (3*a.fourth*a.varFactor)*H^2+w*rational (cutoff p t j)*H
    rational a.mass *
      (q.q1*m+q.q2*(m^2+w)+q.q3*(m^3+3*m*w+sk)+q.q4*(m^4+6*m^2*w+4*m*sk+fourth))
  term .neither + term .minimumOnly + term .maximumOnly + term .both - rational p

private theorem val_add (a b : Expr) (x v z d : ℝ) : (a+b).val x v z d = a.val x v z d+b.val x v z d := rfl
private theorem val_sub (a b : Expr) (x v z d : ℝ) : (a-b).val x v z d = a.val x v z d-b.val x v z d := rfl
private theorem val_mul (a b : Expr) (x v z d : ℝ) : (a*b).val x v z d = a.val x v z d*b.val x v z d := rfl
private theorem val_neg (a : Expr) (x v z d : ℝ) : (-a).val x v z d = -a.val x v z d := rfl
private theorem val_pow (a : Expr) (i : ℕ) (x v z d : ℝ) : (a^i).val x v z d = a.val x v z d^i := rfl
private theorem val_num (i : ℕ) (x v z d : ℝ) : (OfNat.ofNat i:Expr).val x v z d = i := by
  change ((i:ℤ):ℝ)/(max 1 1 : ℕ)=i
  simp

private theorem fixedEnergy_val (p t : ℚ) (M D : Expr) (x v z d : ℝ) :
    (fixedEnergy p t M D).val x v z d = energy p t (M.val x v z d) (D.val x v z d) := by
  simp only [fixedEnergy,val_sub,val_pow,val_mul,rational_val,energy]
  push_cast
  ring

noncomputable def score (p t : ℚ) (M D e : ℝ) (row : WitnessRow) : ℝ :=
  weightedQuartic (fun j => (row.get j).quartic) p t M D e
    (fun j => (cutoff p t j : ℝ)*energy p t M D)

private theorem slice_spec (p t : ℚ) (M D : ℝ) (j : Marks) :
    (branchParameters p t M D j).mean =
      (match j with | .neither => 0 | .minimumOnly => -D | .maximumOnly => M | .both => M-D)
        +((slice p t j).frac:ℝ)*(D-M) ∧
    (branchParameters p t M D j).mass = ((slice p t j).mass:ℝ) ∧
    (branchParameters p t M D j).varianceFactor = ((slice p t j).varFactor:ℝ) ∧
    (branchParameters p t M D j).h = ((slice p t j).fourth:ℝ) ∧
    (branchParameters p t M D j).skewFactor = ((slice p t j).skew:ℝ) := by
  cases j <;> dsimp [slice,Marks.count,branchParameters] <;> push_cast <;> constructor
  all_goals first | trivial | ring

set_option maxHeartbeats 2000000 in
private theorem expression_val (p t e : ℚ) (M D : Expr) (row : WitnessRow) (x v z d : ℝ) :
    (expression p t e M D row).val x v z d = score p t (M.val x v z d) (D.val x v z d) e row - p := by
  let ev := Expr.val x v z d
  have wc (j : Marks) := witness_val (row.get j) x v z d
  have w₁ (j : Marks) := congrArg Four.q1 (wc j)
  have w₂ (j : Marks) := congrArg Four.q2 (wc j)
  have w₃ (j : Marks) := congrArg Four.q3 (wc j)
  have w₄ (j : Marks) := congrArg Four.q4 (wc j)
  simp only [Four.map,Four.ofQuartic] at w₁ w₂ w₃ w₄
  simp only [expression,score,weightedQuartic,Marks.total,val_add,val_sub,val_mul,val_neg,val_pow,
    val_num 0,val_num 3,val_num 4,val_num 6,fixedEnergy_val,Four.map,w₁,w₂,w₃,w₄,rational_val]
  apply congrArg (fun a : ℝ => a - p)
  repeat' apply congrArg₂ (·+·)
  all_goals
    simp only [(slice_spec p t _ _ _).1,(slice_spec p t _ _ _).2.1,
      (slice_spec p t _ _ _).2.2.1,(slice_spec p t _ _ _).2.2.2.1,
      (slice_spec p t _ _ _).2.2.2.2,Quartic.bound,Quartic.val]
    push_cast
    ring

/-- Two fixed-skew endpoint tests and a certified upper bound on residual energy. -/
def skewCheck (b : Box) (p t u : ℚ) (row : WitnessRow) : Bool :=
  decide (0 ≤ u) &&
  (witnessOK row.neither && witnessOK row.minimumOnly && witnessOK row.maximumOnly && witnessOK row.both) &&
  (b.circuit (fun _ _ M D => rational (u^2) - fixedEnergy p t M D)).packedPass &&
  (b.circuit (fun _ _ M D => expression p t (-u) M D row)).packedPass &&
  (b.circuit (fun _ _ M D => expression p t u M D row)).packedPass

theorem skew_bound (b : Box) (row : WitnessRow) (p t u : ℚ)
    (pass : skewCheck b p t u row = true) {α : Type*} [DecidableEq α] {n k : ℕ}
    (P : Population α n k) (hsep : 0 < P.M+P.D)
    (ep : (p:ℝ)=(k:ℝ)/n) (et : (t:ℝ)=1/(n:ℝ))
    (hp : (b.pLo:ℝ) ≤ p ∧ (p:ℝ) ≤ b.pHi) (ht : (b.tLo:ℝ) ≤ t ∧ (t:ℝ) ≤ b.tHi)
    (hM : (b.mLo:ℝ) ≤ P.M ∧ P.M ≤ b.mHi) (hD : (b.dLo:ℝ) ≤ P.D ∧ P.D ≤ b.dHi) :
    (k:ℝ)/n ≤ P.F := by
  obtain ⟨⟨⟨⟨hu,ws⟩,energyPass⟩,loPass⟩,hiPass⟩ := by
    simpa only [skewCheck,Bool.and_eq_true,decide_eq_true_eq] using pass
  obtain ⟨η,ξ,m⟩ := population_moment_data P hsep
  rw [←ep,←et] at m
  rw [←ep]
  have hv (j : Marks) : (row.get j).valid := by
    obtain ⟨⟨⟨w0,w1⟩,w2⟩,w3⟩ := ws
    have w : witnessOK (row.get j) = true := by cases j <;> assumption
    cases e : row.get j <;> simp_all [witnessOK,Witness.valid]
  let Q := fun j => (row.get j).quartic
  have hq : ValidMinorants Q := fun j => ⟨Witness.minorant (hv j),Witness.leading_nonpos (hv j)⟩
  have lower : score p t P.M P.D η row ≤ P.F := by
    apply m.lower Q hq
    intro j
    have cap : (branchParameters p t P.M P.D j).rho ≤ (cutoff p t j : ℝ) := by
      rw [BranchParameters.rho,(slice_spec p t P.M P.D j).2.2.2.1]
      unfold cutoff
      exact_mod_cast (le_max_right 0 (1-6*(slice p t j).fourth))
    have hc : 0 ≤ (cutoff p t j : ℝ) := by exact_mod_cast (le_max_left 0 (1-6*(slice p t j).fourth))
    exact (mul_le_mul_of_nonneg_right cap ((sq_nonneg η).trans m.eta_sq)).trans (mul_le_mul_of_nonneg_left m.xi_le_H hc)
  have energyBound : energy p t P.M P.D ≤ (u:ℝ)^2 := by
    apply sub_nonneg.mp
    exact b.nonneg _ (fun _ _ M D => (u:ℝ)^2-energy p t M D) (by
      intro a b M D x v z d
      simp only [val_sub,rational_val,Rat.cast_pow,fixedEnergy_val]) energyPass hp ht hM hD
  have hu' : 0 ≤ (u:ℝ) := by exact_mod_cast hu
  obtain ⟨hηl,hηu⟩ := abs_le.mp ((sq_le_sq.mp (m.eta_sq.trans (m.xi_le_H.trans energyBound))).trans_eq (abs_of_nonneg hu'))
  have hscore (e : ℚ) (ok : (b.circuit (fun _ _ M D => expression p t e M D row)).packedPass=true) :
      (p:ℝ) ≤ score p t P.M P.D e row :=
    sub_nonneg.mp (b.nonneg _ (fun _ _ M D => score p t M D e row-p)
      (fun _ _ M D x v z d => expression_val p t e M D row x v z d) ok hp ht hM hD)
  obtain ⟨θ,hθ,hθ',hη⟩ := exists_unit_parameter hηl hηu
  have affine : score p t P.M P.D η row =
      (1-θ)*score p t P.M P.D (-u) row+θ*score p t P.M P.D u row := by
    rw [hη]; simp only [score,weightedQuartic,Marks.total,Quartic.bound]; ring
  have hl := hscore (-u) loPass
  have hr := hscore u hiPass
  push_cast at hl
  apply le_trans _ lower
  rw [affine]
  nlinarith only [mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hθ'),mul_le_mul_of_nonneg_left hr hθ]

end MMSFormal.TwoMark.Fixed
