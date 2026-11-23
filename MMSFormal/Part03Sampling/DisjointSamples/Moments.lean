import MMSFormal.Part03Sampling.DisjointSamples.Energy

/-! Finite uniform covariance and the fourth-moment bound on a projected
indicator. The projection need not be normalized; the zero projection is
included in the conclusion. -/
namespace MMSFormal.Spectral
open Finset
variable {ι : Type*} [Fintype ι]

noncomputable def mean (f : ι → ℝ) : ℝ := (∑ i, f i) / Fintype.card ι

theorem mean_const [Nonempty ι] (c : ℝ) : mean (fun _ : ι => c) = c := by
  simp [mean,ne_of_gt (Nat.cast_pos.mpr (Fintype.card_pos (α:=ι)) : (0:ℝ)<_)]

theorem mean_add (f g : ι → ℝ) : mean (fun i => f i+g i) = mean f + mean g := by
  simp [mean,sum_add_distrib,add_div]

theorem mean_sub (f g : ι → ℝ) : mean (fun i => f i-g i) = mean f - mean g := by
  simp [mean,sum_sub_distrib,sub_div]

theorem mean_scale (c : ℝ) (f : ι → ℝ) : mean (fun i => c*f i) = c*mean f := by
  simp [mean,←mul_sum,mul_div_assoc]

theorem mean_nonneg {f : ι → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ mean f :=
  div_nonneg (sum_nonneg (fun i _ => h i)) (Nat.cast_nonneg _)

theorem mean_mono {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (Nat.cast_nonneg _)

theorem mean_cs (f g : ι → ℝ) :
    mean (fun i => f i * g i)^2 ≤ mean (fun i => f i ^ 2)*mean (fun i => g i ^ 2) := by
  unfold mean
  rw [div_pow,div_mul_div_comm,←pow_two]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)

theorem centered_product [Nonempty ι] (f g : ι → ℝ) :
    mean (fun i => (f i-mean f)*(g i-mean g)) =
      mean (fun i => f i*g i)-mean f*mean g := by
  have eq : (fun i => (f i-mean f)*(g i-mean g)) =
      fun i => ((f i*g i - mean f*g i)-mean g*f i)+mean f*mean g := by funext; ring
  rw [eq,mean_add,mean_sub,mean_sub,mean_scale,mean_scale,mean_const]
  ring

theorem centered_square [Nonempty ι] (f : ι → ℝ) :
    mean (fun i => (f i-mean f)^2) = mean (fun i => f i^2) - mean f^2 := by
  simpa only [pow_two] using centered_product f f

theorem covariance_sq [Nonempty ι] (f g : ι → ℝ) :
    (mean (fun i => f i*g i)-mean f*mean g)^2 ≤
    (mean (fun i => f i^2)-(mean f)^2)*(mean (fun i => g i^2)-(mean g)^2) := by
  have h := mean_cs (fun i => f i-mean f) (fun i => g i-mean g)
  simpa only [centered_product,centered_square] using h

/-- A zero/one indicator and its orthogonal linear projection satisfy
E[eg]=E[g²]. A homogeneous kurtosis estimate suffices, including when g=0. -/
theorem projection_mass_bound [Nonempty ι] (e g : ι → ℝ) (B : ℝ)
    (hB : 1 ≤ B) (ev : ∀ i, e i = 0 ∨ e i = 1)
    (proj : mean (fun i => e i*g i) = mean (fun i => (g i)^2))
    (kurt : mean (fun i => (g i)^4) ≤ B * mean (fun i => (g i)^2)^2) :
    let b := mean e
    let W := mean (fun i => (g i)^2)
    W ≤ b*(b + Real.sqrt ((B-1)*b*(1-b))) := by
  let b := mean e
  let W := mean (fun i => (g i)^2)
  let L := mean (fun i => e i * (g i)^2)
  have hb : 0 ≤ b := mean_nonneg (fun i => (ev i).elim (fun h => by simp [h]) (fun h => by simp [h]))
  have hb' : b ≤ 1 := by
    rw [←mean_const (ι:=ι) 1]
    exact mean_mono fun i => (ev i).elim (fun h => by simp [h]) (fun h => by simp [h])
  have hW : 0 ≤ W := mean_nonneg fun _ => sq_nonneg _
  have same : (fun i => e i^2) = e := funext fun i => (ev i).elim (fun h => by simp [h]) (fun h => by simp [h])
  have hcs : W^2 ≤ b*L := by
    have h := mean_cs e (fun i => e i*g i)
    have hleft : (fun i => e i*(e i*g i)) = fun i => e i*g i := by
      funext i; rcases ev i with he|he <;> simp [he]
    have hright : (fun i => (e i*g i)^2) = fun i => e i*(g i)^2 := by
      funext i; rcases ev i with he|he <;> simp [he]
    rwa [hleft,hright,proj,same] at h
  have cv := covariance_sq e (fun i => g i^2)
  have fourth : (fun i => (g i^2)^2) = (fun i => g i^4) := by funext; ring
  rw [same,fourth] at cv
  change (L-b*W)^2 ≤ (b-b^2)*(mean (fun i => g i^4)-W^2) at cv
  change mean (fun i => g i^4) ≤ B*W^2 at kurt
  have var : 0 ≤ b-b^2 := by nlinarith [mul_nonneg hb (sub_nonneg.mpr hb')]
  have bound := cv.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right kurt _) var)
  let R := Real.sqrt ((B-1)*b*(1-b))
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hsR : R^2 = (B-1)*b*(1-b) := Real.sq_sqrt (mul_nonneg (mul_nonneg (sub_nonneg.mpr hB) hb) (sub_nonneg.mpr hb'))
  have p : (L-b*W)^2 ≤ (R*W)^2 := by
    calc
      _ ≤ (b-b^2)*(B*W^2-W^2) := bound
      _ = (R*W)^2 := by rw [mul_pow,hsR]; ring
  have upper : L-b*W ≤ R*W := (le_abs_self _).trans <|
    (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hR hW)).mp (by rwa [sq_abs])
  change W ≤ b*(b+R)
  rcases hW.eq_or_lt with hz|hw
  · rw [←hz]; exact mul_nonneg hb (add_nonneg hb hR)
  apply le_of_mul_le_mul_right (a:=W) _ hw
  nlinarith only [hcs, mul_le_mul_of_nonneg_left upper hb]

end MMSFormal.Spectral
