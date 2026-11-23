import MMSFormal.PartA_TwoMarkedEntries.Induction.PaddingBoundary
import MMSFormal.PartA_TwoMarkedEntries.Quartic
import MMSFormal.PartA_TwoMarkedEntries.LowerRectangles.SecondSigns

namespace MMSFormal.Edition24.Second
open Finset MMS MMS.Sampling MMS37 MMS37.Population
open MMSFormal.Certificates.LargeRoot

noncomputable section
variable {α : Type*} [DecidableEq α] {n k : ℕ} {M D F : ℝ}

private theorem variance4 (s : Finset α) (j : ℕ) (y : α → ℝ) (hn : 4≤s.card) (hj : j≤s.card)
    (centered : ∑ i ∈ s,y i=0) {v h B : ℝ} (hv : varianceCoeff s.card j=v)
    (hh : fourthCoeff s.card j=h) (v0 : 0≤v)
    (cap1 : 3*h ≤ B*v) (cap2 : 1-3*h ≤ B*v) :
    average s j (fun I => (∑ i ∈ I,y i)^4) ≤ B*(v*powerSum y s 2)^2 := by
  let H := powerSum y s 2
  have H4 : 0≤powerSum y s 4 := sum_nonneg fun _ _ => by positivity
  have sq : powerSum y s 4 ≤ H^2 := by
    calc
      _ ≤ ∑ i ∈ s, y i^2*H := sum_le_sum fun i hi => by
        have hi' : y i^2 ≤ H := single_le_sum (f := fun a => y a^2) (fun _ _ => sq_nonneg _) hi
        nlinarith only [mul_nonneg (sq_nonneg (y i)) (sub_nonneg.mpr hi')]
      _ = H^2 := by rw [←sum_mul]; change H*H=H^2; ring
  rw [fourth_moment y s j hn hj centered,hv,hh]
  change v*(1-6*h)*powerSum y s 4+3*v*h*H^2 ≤ B*(v*H)^2
  by_cases sign : 0≤1-6*h
  · nlinarith only [mul_nonneg (mul_nonneg v0 sign) (sub_nonneg.mpr sq),
      mul_le_mul_of_nonneg_right cap2 (mul_nonneg v0 (sq_nonneg H))]
  · nlinarith only [mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos v0 (le_of_not_ge sign)) H4,
      mul_le_mul_of_nonneg_right cap1 (mul_nonneg v0 (sq_nonneg H))]

structure Moments (s : Finset α) (j : ℕ) (y : α → ℝ) (w B : ℝ) : Prop where
  draw : j≤s.card
  mean : average s j (fun I => ∑ i ∈ I,y i)=0
  second : average s j (fun I => (∑ i ∈ I,y i)^2)=w
  fourth : average s j (fun I => (∑ i ∈ I,y i)^4) ≤ B*w^2

theorem frame_moments (f : ResidualFrame α n k M D F) (hk : 4≤k) (hn : 4*k<n)
    (j : Marks) {B : ℝ}
    (caps : let u := branchParameters ((k:ℝ)/n) (1/(n:ℝ)) M D j
            3*u.h≤B*u.varianceFactor ∧ 1-3*u.h≤B*u.varianceFactor) :
    let u := branchParameters ((k:ℝ)/n) (1/(n:ℝ)) M D j
    Moments f.s (k-j.count) f.y (u.varianceFactor*energy ((k:ℝ)/n) (1/(n:ℝ)) M D) B := by
  have card := f.card_eq
  let l := k-j.count
  have counts := Marks.count_le j
  have hj : l≤f.s.card := by dsimp [l]; omega
  have hpos : 0<l := by dsimp [l]; omega
  let ph := branchParameters_physical n k (by omega) (by omega) M D j
  let u := branchParameters ((k:ℝ)/n) (1/(n:ℝ)) M D j
  have hv : varianceCoeff f.s.card l = u.varianceFactor := by rw [card]; exact ph.2.1.symm
  have hh : fourthCoeff f.s.card l = u.h := by rw [card]; exact ph.2.2.1.symm
  have v0 : 0 ≤ u.varianceFactor := by
    rw [←hv]
    unfold varianceCoeff
    have hr : (l:ℝ) ≤ f.s.card := by exact_mod_cast hj
    have hs : (4:ℝ) ≤ f.s.card := by exact_mod_cast (show 4≤f.s.card by omega)
    exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hr)) (mul_nonneg (by positivity) (by linarith))
  rw [←f.norm_eq]
  exact ⟨hj,first_moment _ _ _ (by omega) hj f.centered,by
    rw [←hv]; exact second_moment _ _ _ (by omega) hj f.centered,
    variance4 _ _ _ (by omega) hj f.centered hv hh v0 caps.1 caps.2⟩

omit [DecidableEq α] in
private theorem scaled_mean (s : Finset α) (j : ℕ) (Y : Finset α → ℝ) (c : ℝ) :
    average s j (fun t => Y t/c) = average s j Y/c := by simp only [average,←sum_div]; ring

omit [DecidableEq α] in
/-- Both conditional bounds from standardized quartics, with the fourth moment
bound computed for the actual, finite population. -/
theorem positive_moments {s : Finset α} {j : ℕ} {y : α → ℝ} {w B d f z : ℝ}
    (m : Moments s j y w B) (hd : 0<d) (hz : 1<z) (test : z*w≤d^2)
    (target : f≤(z-1)^2/((z-1)^2+B-1)) (f1 : f≤1) : f≤branchProb s j y d := by
  let Y := fun (I : Finset α) => ∑ i ∈ I,y i
  have w0 : 0≤w := m.second ▸ average_nonneg fun _ _ => sq_nonneg _
  rcases w0.eq_or_lt with eq|pos
  · have z0 : 0=average s j (fun I => Y I^2) := eq.trans m.second.symm
    have den : (s.card.choose j:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos m.draw).ne'
    have summed := (div_eq_zero_iff.mp z0.symm).resolve_right den
    have every := (sum_eq_zero_iff_of_nonneg (s:=s.powersetCard j) (f:=fun I=>Y I^2) (fun _ _ => sq_nonneg _)).mp summed
    apply f1.trans
    rw [branchProb_eq_average]
    conv_lhs => rw [←average_const s j m.draw 1]
    apply average_mono
    intro I hi
    have he : Y I=0 := by nlinarith only [every I hi,sq_nonneg (Y I)]
    change _ ≤ if 0≤d+Y I then 1 else 0
    rw [he,add_zero,if_pos hd.le]
  let σ := Real.sqrt w
  have hσ : 0<σ := Real.sqrt_pos.mpr pos
  have eσ : σ^2=w := Real.sq_sqrt pos.le
  let Z := fun I => Y I/σ
  have e2 : average s j (fun I=>Z I^2)=1 := by
    simp only [Z,div_pow,scaled_mean,eσ]; exact (congrArg (·/w) m.second).trans (div_self pos.ne')
  have e4 : average s j (fun I=>Z I^4)≤B := by
    simp only [Z,div_pow,scaled_mean]
    apply (div_le_iff₀ (pow_pos hσ 4)).mpr
    simpa only [show σ^4=w^2 by rw [←eσ]; ring] using m.fourth
  have bound := squared_cantelli_win s j m.draw Z hz e2 e4
  apply (target.trans bound).trans
  apply average_mono
  intro I _
  change (if 0≤Real.sqrt z+Y I/σ then _ else _) ≤ if 0≤d+Y I then _ else _
  have root := Real.sq_sqrt (show 0≤z by linarith)
  have hz0 := Real.sqrt_nonneg z
  have scale : Real.sqrt z*σ ≤ d := by
    apply le_of_sq_le_sq _ hd.le
    rw [mul_pow,root,eσ]; exact test
  split_ifs with hs hs' hs' <;> try norm_num
  have hr := (le_div_iff₀ hσ).mp (show -Real.sqrt z≤Y I/σ by linarith)
  linarith

omit [DecidableEq α] in
theorem negative_moments {s : Finset α} {j : ℕ} {y : α → ℝ} {w B d f t : ℝ}
    (m : Moments s j y w B) (ht : 0≤t) (tmax : t<3/2) (test : d^2≤t^2*w)
    (target : f≤128*(((3/2:ℝ)-t)^2*(1+(3/2:ℝ)^2)-B+2*(3/2:ℝ)^2-(3/2:ℝ)^4)/(5*(3/2:ℝ)-3*t)^4)
    (f1 : f≤1) : f≤branchProb s j y d := by
  let Y := fun (I : Finset α) => ∑ i ∈ I,y i
  have w0 : 0≤w := m.second ▸ average_nonneg fun _ _ => sq_nonneg _
  rcases w0.eq_or_lt with eq|pos
  · have d0 : d=0 := by nlinarith only [test,congrArg (t^2*·) eq,sq_nonneg d]
    have den : (s.card.choose j:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos m.draw).ne'
    have z0 : 0=average s j (fun I => Y I^2) := eq.trans m.second.symm
    have summed := (div_eq_zero_iff.mp z0.symm).resolve_right den
    have every := (sum_eq_zero_iff_of_nonneg (s:=s.powersetCard j) (f:=fun I=>Y I^2) (fun _ _ => sq_nonneg _)).mp summed
    apply f1.trans
    rw [branchProb_eq_average]
    conv_lhs => rw [←average_const s j m.draw 1]
    apply average_mono
    intro I hi
    have he : Y I=0 := by nlinarith only [every I hi,sq_nonneg (Y I)]
    change _ ≤ if 0≤d+Y I then 1 else 0
    rw [d0,he,zero_add,if_pos le_rfl]
  let σ := Real.sqrt w
  have hσ : 0<σ := Real.sqrt_pos.mpr pos
  have eσ : σ^2=w := Real.sq_sqrt pos.le
  let Z := fun I => Y I/σ
  have e1 : average s j Z=0 := by dsimp only [Z]; rw [scaled_mean,m.mean,zero_div]
  have e2 : average s j (fun I=>Z I^2)=1 := by
    simp only [Z,div_pow,scaled_mean,eσ]; exact (congrArg (·/w) m.second).trans (div_self pos.ne')
  have e4 : average s j (fun I=>Z I^4)≤B := by
    simp only [Z,div_pow,scaled_mean]
    apply (div_le_iff₀ (pow_pos hσ 4)).mpr
    simpa only [show σ^4=w^2 by rw [←eσ]; ring] using m.fourth
  have bound := quartic_win s j m.draw Z (a:=3/2) (s:=t) (by simpa [abs_of_nonneg ht] using tmax) e1 e2 e4
  apply (target.trans bound).trans
  apply average_mono
  intro I _
  change (if 0≤-t+Y I/σ then _ else _) ≤ if 0≤d+Y I then _ else _
  have scale : -d ≤ t*σ := by
    apply le_of_sq_le_sq _ (mul_nonneg ht hσ.le)
    rw [neg_sq,mul_pow,eσ]
    exact test
  split_ifs with hs hs' hs' <;> try norm_num
  have hr := (le_div_iff₀ hσ).mp (show t≤Y I/σ by linarith)
  linarith

end
end MMSFormal.Edition24.Second
