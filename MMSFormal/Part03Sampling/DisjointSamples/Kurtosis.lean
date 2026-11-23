import MMSFormal.Part03Sampling.DisjointSamples.Layers

namespace MMSFormal.Spectral
open Finset MMS.Sampling
open scoped RealInnerProductSpace
variable {α : Type*} [DecidableEq α]

/-- Degree at most one on a uniform layer is exactly an affine statistic
of the selected labels. -/
theorem affine_representation {U : Finset α} {s : ℕ} {g : Shell U s}
    (hg : g ∈ level U s 2) :
    ∃ c : ℝ, ∃ x : α → ℝ, ∀ T : Layer U s, g T = c + ∑ i ∈ T.val, x i := by
  classical
  change g ∈ Submodule.span ℝ _ at hg
  induction hg using Submodule.span_induction with
  | mem g h =>
    obtain ⟨A,hA,hd,rfl⟩ := h
    rcases Nat.eq_zero_or_pos A.card with h|h
    · rw [card_eq_zero.mp h]
      exact ⟨1,fun _ => 0,by intro T; simp [basisVector,restrict,incidence]⟩
    · obtain ⟨a,rfl⟩ := card_eq_one.mp (show A.card=1 by omega)
      refine ⟨0,fun i => if i=a then 1 else 0,?_⟩
      intro T
      simp [basisVector,restrict,incidence]
  | zero => exact ⟨0,fun _ => 0,by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨c,x,hx⟩ := hf
    obtain ⟨d,y,hy⟩ := hg
    exact ⟨c+d, fun i => x i+y i, fun T => by simp [hx,hy,sum_add_distrib]; ring⟩
  | smul a f _ hf =>
    obtain ⟨c,x,hx⟩ := hf
    exact ⟨a*c,fun i => a*x i,fun T => by simp [hx,←mul_sum,mul_add]⟩

theorem centered_representation {U : Finset α} {s : ℕ} {g : Shell U s}
    (hU : 0 < U.card) (hs : s ≤ U.card) (hg : g ∈ level U s 2)
    (hc : g ∈ (level U s 1)ᗮ) :
    ∃ x : α → ℝ, (∑ i ∈ U, x i)=0 ∧ ∀ T : Layer U s, g T=∑ i ∈ T.val, x i := by
  letI := layer_nonempty hs
  obtain ⟨c,a,ha⟩ := affine_representation hg
  let m := (∑ i ∈ U, a i)/(U.card:ℝ)
  let x := fun i => a i-m
  have hU' : (U.card:ℝ) ≠ 0 := by exact_mod_cast hU.ne'
  have hx : (∑ i ∈ U, x i) = 0 := by
    simp [x,m,sum_sub_distrib]
    field_simp <;> ring
  have hT (T : Layer U s) : g T = (c+(s:ℝ)*m) + ∑ i ∈ T.val, x i := by
    rw [ha]
    simp [x,sum_sub_distrib,(mem_powersetCard.mp T.prop).2]
  have hzero := (centered_iff hs g).mp hc
  simp_rw [hT] at hzero
  rw [mean_add,mean_const,mean_restrict _ _ (fun T => ∑ i ∈ T, x i),
    first_moment x U s hU hs hx,add_zero] at hzero
  exact ⟨x,hx,fun T => by rw [hT,hzero,zero_add]⟩

/-- The whole first-degree space inherits the fourth-moment bound from the
exact finite-population first, second and fourth moments. The two scalar
hypotheses are the only numerical checks on the kurtosis parameter. -/
theorem kurtosis_on_linear {U : Finset α} {s : ℕ} {g : Shell U s} (B : ℝ)
    (hU : 4 ≤ U.card) (hs : s ≤ U.card) (hg : g ∈ level U s 2) (hc : g ∈ (level U s 1)ᗮ)
    (h1 : 3*fourthCoeff U.card s ≤ B*varianceCoeff U.card s)
    (h2 : 1-3*fourthCoeff U.card s ≤ B*varianceCoeff U.card s) :
    mean (fun T => (g T)^4) ≤ B * mean (fun T => (g T)^2)^2 := by
  obtain ⟨x,hx,hg⟩ := centered_representation (by omega) hs hg hc
  simp_rw [hg]
  rw [mean_restrict _ _ (fun T => (∑ i ∈ T,x i)^4),
    mean_restrict _ _ (fun T => (∑ i ∈ T,x i)^2),
    fourth_moment x U s hU hs hx,second_moment x U s (by omega) hs hx]
  have hn : (0:ℝ) ≤ varianceCoeff U.card s := by
    have hc : (1:ℝ) ≤ U.card := by exact_mod_cast (show 1 ≤ U.card by omega)
    have hsc : (s:ℝ) ≤ U.card := by exact_mod_cast hs
    unfold varianceCoeff
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hsc))
      (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hc))
  have hfour : 0 ≤ powerSum x U 4 := sum_nonneg fun _ _ => by positivity
  have h24 : powerSum x U 4 ≤ (powerSum x U 2)^2 := by
    have h := sum_sq_le_sq_sum_of_nonneg (s:=U) (f:=fun i => (x i)^2) (fun i _ => sq_nonneg _)
    simpa only [powerSum,←pow_mul] using h
  rcases le_total 0 (1-6*fourthCoeff U.card s) with h|h
  · have h4 := mul_le_mul_of_nonneg_left h24 (mul_nonneg hn h)
    have hb := mul_le_mul_of_nonneg_right h2 (mul_nonneg hn (sq_nonneg (powerSum x U 2)))
    nlinarith only [h4,hb]
  · have h4 := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hn h) hfour
    have hb := mul_le_mul_of_nonneg_right h1 (mul_nonneg hn (sq_nonneg (powerSum x U 2)))
    nlinarith only [h4,hb]

end MMSFormal.Spectral
