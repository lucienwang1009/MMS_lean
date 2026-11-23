import MMSFormal.Part04LargeEntries.PositiveEntry.StripBounds

namespace MMSFormal.Spectral

noncomputable def rootTerm (B z : ℝ) := Real.sqrt ((B-1)*z*(1-z))

noncomputable def shape (R S B z : ℝ) := S+(R-2*S)*z+(R-S)*rootTerm B z

noncomputable def scaledShape (q B z : ℝ) :=
  q^3 + (q-2*q^3)*z + (q-q^3)*rootTerm B z

theorem root_mono {B x y : ℝ} (hB : 1≤B) (hxy : x≤y) (h : y≤1/2) :
    rootTerm B x ≤ rootTerm B y := by
  apply Real.sqrt_le_sqrt
  rw [mul_assoc,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hB)
  have hz : 0 ≤ 1-(x+y) := by linarith
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) hz]

theorem shape_upper {R S B x y t : ℝ} (hS : 0≤S) (hRS : 2*S≤R)
    (hB : 1≤B) (hxy : x≤y) (hy : y≤1/2) (ht : rootTerm B y ≤ t) :
    shape R S B x ≤ S+(R-2*S)*y+(R-S)*t := by
  unfold shape
  exact add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left hxy (by linarith)) _)
    (mul_le_mul_of_nonneg_left ((root_mono hB hxy hy).trans ht) (by linarith))

private theorem slope_mono {q h : ℝ} (q0 : 0≤q) (qh : q≤h) (hh : h≤1/3) :
    q-2*q^3≤h-2*h^3 ∧ q-q^3≤h-h^3 := by
  have h0 := q0.trans qh
  have hh2 := (sq_le_sq₀ h0 (by norm_num : (0:ℝ)≤1/3)).mpr hh
  have qq := (sq_le_sq₀ q0 h0).mpr qh
  have qhm := mul_le_mul_of_nonneg_right qh h0
  have pos : 0≤1-2*(q^2+q*h+h^2) := by nlinarith only [hh2,qq,qhm]
  have pos' : 0≤1-(q^2+q*h+h^2) := by nlinarith only [hh2,qq,qhm]
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr qh) pos]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr qh) pos']

theorem scaled_upper {q h B x y t : ℝ} (q0 : 0≤q) (qh : q≤h) (hh : h≤1/3)
    (hB : 1≤B) (hx : 0≤x) (hxy : x≤y) (hy : y≤1/2) (ht : rootTerm B y ≤ t) :
    scaledShape q B x ≤ h^3+(h-2*h^3)*y+(h-h^3)*t := by
  have h0 := q0.trans qh
  have slope := slope_mono q0 qh hh
  have sa := slope_mono (q:=0) (h:=h) (by norm_num) h0 hh
  norm_num at sa
  unfold scaledShape
  exact add_le_add (add_le_add (by gcongr) (mul_le_mul slope.1 hxy hx (sub_nonneg.mpr sa.1)))
    (mul_le_mul slope.2 ((root_mono hB hxy hy).trans ht) (Real.sqrt_nonneg _) (sub_nonneg.mpr sa.2))

/-- The scalar function used for the endpoint comparison decreases from a
to A for either an absolute threshold U or a threshold proportional to q. -/
private theorem target_ratio {q U a A : ℝ} (q0 : 0≤q) (ha : a≤A) (hA : A<1)
    (hlo : q*A≤U) (hhi : U≤q) :
    (U-q*A)^2/(1-A) ≤ (U-q*a)^2/(1-a) := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  have hL : 0≤q-U := by linarith
  have h1 : q-U≤q*(1-A) := by linarith only [hlo]
  have h2 : q-U≤q*(1-a) := h1.trans (mul_le_mul_of_nonneg_left (by linarith) q0)
  have h3 := mul_le_mul h1 h2 hL (hL.trans h1)
  have hb : 0 ≤ q^2*(1-A)*(1-a)-(q-U)^2 := by nlinarith only [h3]
  nlinarith only [mul_nonneg (sub_nonneg.mpr ha) hb]

theorem fixed_endpoint {q a A R S B U t P : ℝ} (q0 : 0<q) (ha : 0≤a)
    (cap : a≤A) (hA : A<1) (hZ : q*A≤1/2) (hlo : q*A≤U) (hhi : U≤q)
    (hS : 0≤S) (hRS : 2*S≤R) (hB : 1≤B) (ht : rootTerm B (q*A) ≤ t)
    (pass : q*(S+(R-2*S)*(q*A)+(R-S)*t) ≤ (U-q*A)^2/(1-A))
    (upper : P≤q*a+Real.sqrt (q*(1-a)*shape R S B (q*a))) : P≤U := by
  have small := shape_upper hS hRS hB (mul_le_mul_of_nonneg_left cap q0.le) hZ ht
  have bound := (mul_le_mul_of_nonneg_left small q0.le).trans (pass.trans (target_ratio q0.le cap hA hlo hhi))
  have hsq := (le_div_iff₀ (by linarith : 0<1-a)).mp bound
  have hpos : 0≤U-q*a := sub_nonneg.mpr ((mul_le_mul_of_nonneg_left cap q0.le).trans hlo)
  have cmp : Real.sqrt (q*(1-a)*shape R S B (q*a)) ≤ U-q*a :=
    (Real.sqrt_le_iff).mpr ⟨hpos,by linarith only [hsq]⟩
  linarith only [cmp,upper]

theorem continuous_endpoint {q h a A B β t P : ℝ} (q0 : 0<q) (qh : q≤h) (hh : h≤1/3)
    (ha : 0≤a) (cap : a≤A) (hA : A<1) (hZ : h*A≤1/2) (hlo : A≤β) (hhi : β≤1)
    (hB : 1≤B) (ht : rootTerm B (h*A) ≤ t)
    (pass : h^3+(h-2*h^3)*(h*A)+(h-h^3)*t < (β-A)^2/(1-A))
    (upper : P≤q*a+Real.sqrt (q*(1-a)*shape (q^2) (q^4) B (q*a))) : P<β*q := by
  have small := scaled_upper q0.le qh hh hB (mul_nonneg q0.le ha)
    (mul_le_mul qh cap ha (q0.le.trans qh)) hZ ht
  have rr := target_ratio (q:=1) (by norm_num) cap hA (by simpa using hlo) hhi
  simp only [one_mul] at rr
  have b := (small.trans_lt pass).trans_le rr
  have hsq := (lt_div_iff₀ (by linarith : 0<1-a)).mp b
  have pp : a<β := by
    by_contra! h
    have e : a=β := le_antisymm (cap.trans hlo) h
    have sa := slope_mono (q:=0) (h:=q) (by norm_num) q0.le (qh.trans hh)
    norm_num at sa
    have s0 : 0≤scaledShape q B (q*a) := add_nonneg
      (add_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr sa.1) (mul_nonneg q0.le ha)))
      (mul_nonneg (sub_nonneg.mpr sa.2) (Real.sqrt_nonneg _))
    have n := mul_nonneg s0 (by linarith : 0≤1-a)
    rw [e] at hsq n
    linarith only [hsq,n]
  have rad := mul_lt_mul_of_pos_left hsq (sq_pos_of_pos q0)
  have hpos : 0<β*q-q*a := by nlinarith only [mul_pos q0 (sub_pos.mpr pp)]
  have cmp : Real.sqrt (q*(1-a)*shape (q^2) (q^4) B (q*a)) < β*q-q*a := by
    apply Real.sqrt_lt' hpos |>.mpr
    unfold scaledShape at rad
    unfold shape
    linarith only [rad]
  linarith only [cmp,upper]

/-- The loose odds bound is convex in q, so the two rational endpoints suffice. -/
theorem odds_cap {q l h A M M₀ a : ℝ} (hm : 0<M₀) (hM : M₀≤M) (lh : l<h)
    (ql : l≤q) (qh : q≤h) (ha : a<1) (hA : A<1)
    (loose : a/(1-a) ≤ (1+q)^2/M^2-q)
    (left : (1+l)^2/M₀^2-l ≤ A/(1-A)) (right : (1+h)^2/M₀^2-h ≤ A/(1-A)) : a≤A := by
  have cap : (1+q)^2/M^2 ≤ (1+q)^2/M₀^2 :=
    div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hm) ((sq_le_sq₀ hm.le (hm.le.trans hM)).mpr hM)
  let C := A/(1-A)
  have L := (div_le_iff₀ (sq_pos_of_pos hm)).mp (show (1+l)^2/M₀^2 ≤ C+l by linarith only [left])
  have H := (div_le_iff₀ (sq_pos_of_pos hm)).mp (show (1+h)^2/M₀^2 ≤ C+h by linarith only [right])
  have convex : (1+q)^2 ≤ (C+q)*M₀^2 := by
    apply le_of_mul_le_mul_left (a:=h-l) _ (sub_pos.mpr lh)
    nlinarith only [mul_le_mul_of_nonneg_left L (sub_nonneg.mpr qh),
      mul_le_mul_of_nonneg_left H (sub_nonneg.mpr ql),
      mul_nonneg (sub_nonneg.mpr lh.le) (mul_nonneg (sub_nonneg.mpr ql) (sub_nonneg.mpr qh))]
  have h := (div_le_iff₀ (sq_pos_of_pos hm)).mpr convex
  have le : a/(1-a) ≤ A/(1-A) := by change _ ≤ C; linarith only [cap,h,loose]
  have eq := (div_le_div_iff₀ (sub_pos.mpr ha) (sub_pos.mpr hA)).mp le
  linarith only [eq]

end MMSFormal.Spectral
