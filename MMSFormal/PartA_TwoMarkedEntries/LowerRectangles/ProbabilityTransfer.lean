import MMSFormal.PartA_TwoMarkedEntries.LowerRectangles.SecondSigns

namespace MMSFormal.Edition24.Second
open MMSFormal.Certificates.LargeRoot
noncomputable section

private theorem cforms (p t M D : ℝ) (j : Marks) :
    let u := branchParameters p t M D j
    let V := 1-2*t
    let s := p-(j.count:ℝ)*t
    u.h = (s-t)*(V-s-t)/((V-2*t)*(V-3*t)) ∧
    u.varianceFactor = s*(V-s)/(V*(V-t)) := by
  cases j <;> simp [Marks.count,branchParameters]

theorem caps {p t M D : ℝ} (j : Marks) (B : ℚ) (_ht : 0≤t) (ht' : t≤1/32)
    (h1 : 0≤(Check.fourthLow j.count B).poly (Rat.cast : ℚ→ℝ) p t M D)
    (h2 : 0≤(Check.fourthHigh j.count B).poly (Rat.cast : ℚ→ℝ) p t M D) :
    let u := branchParameters p t M D j
    3*u.h≤(B:ℝ)*u.varianceFactor ∧ 1-3*u.h≤(B:ℝ)*u.varianceFactor := by
  let V := 1-2*t
  let s := p-(j.count:ℝ)*t
  let c := s*(V-s)
  let h := (s-t)*(V-s-t)
  let cd := V*(V-t)
  let hd := (V-2*t)*(V-3*t)
  have cpos : 0<cd := mul_pos (by dsimp [V]; linarith) (by dsimp [V]; linarith)
  have hpos : 0<hd := mul_pos (by dsimp [V]; linarith) (by dsimp [V]; linarith)
  simp only [Check.poly,Rat.cast_natCast] at h1 h2
  change 0 ≤ (B:ℝ)*c*hd-3*h*cd at h1
  change 0 ≤ (B:ℝ)*c*hd-(hd-3*h)*cd at h2
  dsimp only
  rw [(cforms p t M D j).1,(cforms p t M D j).2]
  change 3*(h/hd)≤(B:ℝ)*(c/cd) ∧ 1-3*(h/hd)≤(B:ℝ)*(c/cd)
  rw [←mul_div_assoc,←mul_div_assoc,show 1-3*h/hd=(hd-3*h)/hd by field_simp]
  exact ⟨(div_le_div_iff₀ hpos cpos).mpr (by linarith only [h1]),
    (div_le_div_iff₀ hpos cpos).mpr (by linarith only [h2])⟩

theorem standard {p t M D : ℝ} (j : Marks) (allowed : j≠.minimumOnly)
    (z : ℚ) (upper : Bool) (hp : 0<p) (hp' : p<1) (_ht : 0≤t) (ht' : t≤1/32)
    (check : 0≤(Check.standardized j.count z upper).poly (Rat.cast : ℚ→ℝ) p t M D) :
    let u := branchParameters p t M D j
    let w := u.varianceFactor*energy p t M D
    if upper then u.mean^2≤(z:ℝ)*w else (z:ℝ)*w≤u.mean^2 := by
  let V := 1-2*t
  let s := p-(j.count:ℝ)*t
  let c := s*(V-s)
  let cd := V*(V-t)
  let P := p*(1-p)
  let E := (1-t)*V-P*(V*(M*M+D*D)+t*(M-D)*(M-D))
  let b := (if j.count=0 then 0 else if j.count=1 then M else M-D)*V+s*(D-M)
  have hV : 0<V := by dsimp [V]; linarith
  have hcd : 0<cd := mul_pos hV (by dsimp [V]; linarith)
  have hP : 0<P := mul_pos hp (sub_pos.mpr hp')
  have he : energy p t M D=E/(P*V) := by
    change (1-t)/P-M^2-D^2-(M-D)^2*t/V = E/(P*V)
    dsimp [E]
    field_simp [hP.ne',hV.ne']
    ring
  have shift : (branchParameters p t M D j).mean = b/V := by
    have ex (a : ℝ) : a+s*(D-M)/V=(a*V+s*(D-M))/V := by field_simp
    cases j with
    | neither => simp [branchParameters,b,s,Marks.count,V]
    | minimumOnly => contradiction
    | maximumOnly => simpa [branchParameters,b,s,Marks.count,V] using ex M
    | both => exact ex (M-D)
  have cv : (branchParameters p t M D j).varianceFactor=c/cd := (cforms p t M D j).2
  let denom := cd*P*V^2
  have hden : 0<denom := by dsimp [denom]; positivity
  have eA : (b/V)^2*denom=b*b*cd*P := by dsimp [denom]; field_simp
  have eW : (z:ℝ)*(c/cd*(E/(P*V)))*denom = (z:ℝ)*c*E*V := by dsimp [denom]; field_simp
  simp only [Check.poly,Rat.cast_natCast,Rat.cast_zero] at check
  dsimp only
  rw [he,shift,cv]
  cases upper with
  | false =>
    change 0≤b*b*cd*P-(z:ℝ)*c*E*V at check
    exact le_of_mul_le_mul_right (by rw [eA,eW]; exact sub_nonneg.mp check) hden
  | true =>
    change 0≤(z:ℝ)*c*E*V-b*b*cd*P at check
    exact le_of_mul_le_mul_right (by rw [eA,eW]; exact sub_nonneg.mp check) hden

theorem score {p t M D : ℝ} (f₀ f₁ : ℚ) (f₂ : Option ℚ) (_ht : 0≤t) (ht' : t≤1/32)
    (check : 0≤(Check.score f₀ f₁ f₂).poly (Rat.cast : ℚ→ℝ) p t M D) :
    let u := branchParameters p t M D
    let both := f₂.elim ((p-2*t)/(1-2*t)) (Rat.cast : ℚ→ℝ)
    p ≤ (u .neither).mass*f₀+(u .maximumOnly).mass*f₁+(u .both).mass*both := by
  have h1 : 0<1-t := by linarith
  have h2 : 0<1-2*t := by linarith
  let A := (1-p)*(1-p-t)*f₀+p*(1-p)*f₁
  let C := p*(p-t)
  let V := 1-2*t
  let T := 1-t
  let r := f₂.elim ((p-2*t)/V) (Rat.cast : ℚ→ℝ)
  let q := match f₂ with | some q => (q:ℝ)*V | none => p-2*t
  have rq : r*V=q := by cases f₂ <;> simp [r,q,h2.ne',V]
  change 0≤(A-p*T)*V+C*q at check
  change p≤(1-p)*(1-p-t)/T*f₀+p*(1-p)/T*f₁+C/T*r
  apply le_of_mul_le_mul_right (a:=T) _ h1
  have hT : T≠0 := h1.ne'
  rw [add_mul,add_mul,show (1-p)*(1-p-t)/T*f₀*T=(1-p)*(1-p-t)*f₀ by field_simp [hT],
    show p*(1-p)/T*f₁*T=p*(1-p)*f₁ by field_simp [hT],show C/T*r*T=C*r by field_simp [hT]]
  change p*T ≤ A+C*r
  apply le_of_mul_le_mul_right (a:=V) _ h2
  linarith only [check,congrArg (C*·) rq]

end
end MMSFormal.Edition24.Second
