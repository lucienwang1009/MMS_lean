import MMSFormal.Part05StartingInterval.PolynomialBounds.MomentEightData
import MMSFormal.Part03Sampling.FiniteSampling

/-! Two independent draws from the residual population, weighted by squared coordinate.
The uniform law at zero energy makes all power-sum identities valid there as well. -/
namespace MMSFormal.TwoMark.Archive
open Finset MMS.Sampling

def drawPowers (as : List ℕ) := (as.filter (· > 2)).map (· - 2)

noncomputable def symPower (i j : ℕ) (z w : ℝ) : ℝ := (z^i*w^j + w^i*z^j)/2

noncomputable def drawKernel (as : List ℕ) (H z w : ℝ) : ℝ :=
  let g := drawPowers as
  H^as.length * symPower (g.getD 0 0) (g.getD 1 0) z w

variable {ι : Type*}

structure DrawLaw (s : Finset ι) (y : ι → ℝ) (H : ℝ) where
  weight : ι → ℝ
  nonneg : ∀ i ∈ s, 0 ≤ weight i
  total : ∑ i ∈ s, weight i = 1
  share : ∀ i ∈ s, H * weight i = y i ^ 2

noncomputable def drawLaw (s : Finset ι) (y : ι → ℝ) (hne : s.Nonempty)
    {H : ℝ} (hH : powerSum y s 2 = H) : DrawLaw s y H := by
  classical
  have hcard : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr hne
  by_cases zero : H = 0
  · refine ⟨fun _ => 1/s.card,fun _ _ => by positivity,by simp [hcard.ne'],?_⟩
    intro i hi
    have := single_le_sum (fun i (_ : i ∈ s) => sq_nonneg (y i)) hi
    change y i ^ 2 ≤ powerSum y s 2 at this
    rw [zero,zero_mul]
    linarith [sq_nonneg (y i),hH,zero]
  · have pos : 0 < H := lt_of_le_of_ne (hH ▸ sum_nonneg fun i _ => sq_nonneg (y i)) (Ne.symm zero)
    refine ⟨fun i => y i ^ 2/H,fun _ _ => by positivity,?_,fun _ _ => by field_simp⟩
    rw [←sum_div]; change powerSum y s 2 / H = 1; rw [hH,div_self zero]

noncomputable def DrawLaw.expect {s : Finset ι} {y H} (L : DrawLaw s y H) :
    (ℝ → ℝ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ i ∈ s, L.weight i * ∑ j ∈ s, L.weight j * f (y i) (y j)
  map_add' f g := by simp [mul_add,sum_add_distrib]
  map_smul' a f := by
    simp only [RingHom.id_apply,Pi.smul_apply,smul_eq_mul]
    simp_rw [mul_left_comm (L.weight _) a, ← mul_sum]
    simp_rw [mul_left_comm (L.weight _) a, ← mul_sum]

variable {s : Finset ι} {y : ι → ℝ} {H : ℝ}

theorem DrawLaw.expect_const (L : DrawLaw s y H) (c : ℝ) :
    L.expect (fun _ _ => c) = c := by
  change (∑ i ∈ s, L.weight i * ∑ j ∈ s, L.weight j * c) = c
  simp_rw [←sum_mul,L.total,one_mul]

theorem DrawLaw.le_expect (L : DrawLaw s y H) {f : ℝ → ℝ → ℝ} {c : ℝ}
    (h : ∀ i ∈ s, ∀ j ∈ s, c ≤ f (y i) (y j)) : c ≤ L.expect f := by
  rw [← L.expect_const c]
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (L.nonneg i hi)
  exact sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (h i hi j hj) (L.nonneg j hj))

private noncomputable def DrawLaw.μ (L : DrawLaw s y H) (a : ℕ) : ℝ :=
  ∑ i ∈ s, L.weight i * (y i)^a

private theorem DrawLaw.μ_zero (L : DrawLaw s y H) : L.μ 0 = 1 := by simp [DrawLaw.μ,L.total]

private theorem DrawLaw.power (L : DrawLaw s y H) (a : ℕ) (ha : 2 ≤ a) :
    powerSum y s a = H * L.μ (a-2) := by
  rw [DrawLaw.μ,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [← mul_assoc,L.share i hi,← pow_add]
  congr 1; omega

private theorem DrawLaw.expects_product (L : DrawLaw s y H) (a b : ℕ) :
    L.expect (fun z w => z^a*w^b) = L.μ a * L.μ b := by
  change (∑ i ∈ s, L.weight i * ∑ j ∈ s, L.weight j * (y i ^ a * y j ^ b)) = _
  simp_rw [mul_left_comm (L.weight _) (y _ ^ a),← mul_sum,← mul_assoc,← sum_mul]
  rfl

private theorem DrawLaw.expects_sym (L : DrawLaw s y H) (a b : ℕ) :
    L.expect (symPower a b) = L.μ a * L.μ b := by
  have he : symPower a b = (1/2:ℝ) •
      ((fun z w : ℝ => z^a*w^b) + (fun z w : ℝ => z^b*w^a)) := by
    funext z w; change _ = (1/2:ℝ)*(z^a*w^b+z^b*w^a); unfold symPower; ring
  rw [he,map_smul,map_add,L.expects_product,L.expects_product]
  simp only [smul_eq_mul]; ring

private theorem DrawLaw.factor_shape (L : DrawLaw s y H) (as : List ℕ)
    (ha : ∀ a ∈ as, 2 ≤ a) :
    (as.map (powerSum y s)).prod = H^as.length * ((drawPowers as).map L.μ).prod := by
  induction as with
  | nil => simp [drawPowers]
  | cons a as ih =>
    have h := ha a List.mem_cons_self
    have htail := ih (fun b hb => ha b (List.mem_cons_of_mem _ hb))
    by_cases h' : 2 < a
    · simp [drawPowers,List.filter_cons,h',L.power a h,htail,pow_succ]; ring
    · have he : a = 2 := by omega
      subst a
      simp [drawPowers,List.filter_cons, L.power 2 (by decide),L.μ_zero,htail,pow_succ]; ring

private theorem three_mul_drawLength (as : List ℕ) : 3*(drawPowers as).length ≤ as.sum := by
  induction as with
  | nil => decide
  | cons a as ih =>
    by_cases h : 2 < a <;> simp [drawPowers,List.filter_cons,h] at ih ⊢ <;> omega

theorem DrawLaw.kernel_shape (L : DrawLaw s y H) (as : List ℕ)
    (ha : ∀ a ∈ as, 2 ≤ a) (hd : as.sum ≤ 8) :
    L.expect (drawKernel as H) = (as.map (powerSum y s)).prod := by
  let g := drawPowers as
  have he : drawKernel as H = H^as.length • symPower (g.getD 0 0) (g.getD 1 0) := by rfl
  rw [he,map_smul,L.expects_sym,L.factor_shape as ha]
  have hg : g.length ≤ 2 := by have := three_mul_drawLength as; dsimp [g]; omega
  change H^as.length * (L.μ (g.getD 0 0) * L.μ (g.getD 1 0)) =
    H^as.length * (g.map L.μ).prod
  congr 1
  generalize g = ls at hg ⊢
  rcases ls with _ | ⟨a,_ | ⟨b,_ | ⟨c,cs⟩⟩⟩ <;> simp_all [L.μ_zero,List.getD]

end MMSFormal.TwoMark.Archive
