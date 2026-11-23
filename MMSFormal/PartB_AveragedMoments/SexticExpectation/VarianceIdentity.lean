import MMSFormal.Part03Sampling.ConditionalMoments
import MMSFormal.Part05StartingInterval.PolynomialBounds.MomentEightSampling
import MMSFormal.Part05StartingInterval.PolynomialBounds.MomentEightDraws

/-! The sextic reduction of Appendix B. All averages refer to the original
uniform fixed-size sample and to the squared-entry law on population labels. -/

namespace MMSFormal.Edition24.Sextic
open Finset MMS.Sampling MMSFormal.MomentEight MMSFormal.TwoMark.Archive

noncomputable section

def jCoeff (m s : ℕ) : ℝ :=
  ((s:ℝ)-2)*((m:ℝ)-s-2) / (((m:ℝ)-4)*((m:ℝ)-5))

def skew (m s i : ℕ) : ℝ := ((m:ℝ)-2*s)/((m:ℝ)-2*i)

private def prob (m s i : ℕ) : ℝ := (s.choose i : ℝ) / m.choose i

/-- The five inclusion-exclusion coefficients for the centered moments up to degree six. -/
private theorem coefficients (m s : ℕ) (hm : 6 ≤ m) :
    let P := prob m s
    let c := varianceCoeff m s
    let h := fourthCoeff m s
    P 1-P 2 = c ∧
    P 1-3*P 2+2*P 3 = c*skew m s 1 ∧
    P 2-2*P 3+P 4 = c*h ∧
    P 2-4*P 3+5*P 4-2*P 5 = c*h*skew m s 2 ∧
    P 3-3*P 4+3*P 5-P 6 = c*h*jCoeff m s := by
  have h6 : (6:ℝ) ≤ m := by exact_mod_cast hm
  dsimp only
  let D (i : ℕ) := (m:ℝ) - i
  have nz (i : ℕ) (hi : i < 6) : D i ≠ 0 := by
    dsimp [D]
    exact sub_ne_zero.mpr (by exact_mod_cast (show m ≠ i by omega))
  have n0 : (m:ℝ) ≠ 0 := by linarith
  have n1 := nz 1 (by decide)
  have n2 := nz 2 (by decide)
  have n3 := nz 3 (by decide)
  have n4 := nz 4 (by decide)
  have n5 := nz 5 (by decide)
  norm_num [D] at n1 n2 n3 n4 n5
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    norm_num [prob,Nat.cast_choose_eq_descPochhammer_div,descPochhammer_succ_eval,
      Nat.factorial,varianceCoeff,fourthCoeff,skew,jCoeff] <;>
    field_simp [n0,n1,n2,n3,n4,n5] <;> ring


private theorem shapeCoeff_cons (m s n : ℕ) (i : ℤ) (ts : List (ℕ × ℤ)) :
    (shapeCoeff m s ((n,i)::ts) : ℝ) = i * prob m s n + shapeCoeff m s ts := by
  simp [shapeCoeff, prob, Rat.cast_div, mul_div_assoc]

private theorem shapeCoeff_nil (m s : ℕ) : (shapeCoeff m s [] : ℝ) = 0 := by
  simp [shapeCoeff]

variable {α : Type*} [DecidableEq α]

theorem fifth_moment (S : Finset α) (y : α → ℝ) (s : ℕ)
    (hm : 6 ≤ S.card) (hs : s ≤ S.card) (centered : ∑ i ∈ S, y i = 0) :
    let m := S.card
    let c := varianceCoeff m s
    let h := fourthCoeff m s
    let P := powerSum y S
    average S s (fun T => (∑ i ∈ T, y i)^5) =
      c*(skew m s 1-12*h*skew m s 2)*P 5 + 10*c*h*skew m s 2*P 2*P 3 := by
  dsimp only
  rw [sampleMomentOfDegree S y s 5 (by decide) (by omega) hs centered]
  obtain ⟨_, h3, _, h5, _⟩ := coefficients S.card s (by omega)
  norm_num [shapeTerms, momentTable, shapeCoeff_cons, shapeCoeff_nil]
  linear_combination powerSum y S 5 * h3 +
      (10*powerSum y S 2*powerSum y S 3 -12*powerSum y S 5)*h5

theorem sixth_moment (S : Finset α) (y : α → ℝ) (s : ℕ)
    (hm : 6 ≤ S.card) (hs : s ≤ S.card) (centered : ∑ i ∈ S, y i = 0) :
    let m := S.card
    let c := varianceCoeff m s
    let h := fourthCoeff m s
    let j := jCoeff m s
    let P := powerSum y S
    average S s (fun T => (∑ i ∈ T, y i)^6) =
      c*(1-30*h+120*h*j)*P 6 + 15*c*h*(1-6*j)*P 2*P 4 +
      10*c*h*(1-4*j)*(P 3)^2 + 15*c*h*j*(P 2)^3 := by
  dsimp only
  rw [sampleMomentOfDegree S y s 6 (by decide) hm hs centered]
  obtain ⟨h2, _, h4, _, h6⟩ := coefficients S.card s (by omega)
  norm_num [shapeTerms, momentTable, shapeCoeff_cons, shapeCoeff_nil]
  linear_combination powerSum y S 6*h2 +
    (15*powerSum y S 2*powerSum y S 4+10*(powerSum y S 3)^2-30*powerSum y S 6)*h4 +
    (15*(powerSum y S 2)^3-90*powerSum y S 2*powerSum y S 4-40*(powerSum y S 3)^2+
      120*powerSum y S 6)*h6


/-- Expectation for an entry drawn with probability proportional to its square.
The normalization in the variance theorem makes the weights sum to one. -/
def draw (S : Finset α) (y : α → ℝ) (c : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ i ∈ S, c*(y i)^2*f (y i)

private theorem draw_pow (S : Finset α) (y : α → ℝ) (c : ℝ) (a : ℕ) :
    draw S y c (fun x => x^a) = c*powerSum y S (2+a) := by
  simp only [draw, powerSum, pow_add, mul_sum, mul_assoc]

private theorem draw_add (S : Finset α) (y : α → ℝ) (c : ℝ) (f g : ℝ → ℝ) :
    draw S y c (fun x => f x+g x) = draw S y c f + draw S y c g := by
  simp [draw,mul_add,sum_add_distrib]

private theorem draw_mul (S : Finset α) (y : α → ℝ) (c a : ℝ) (f : ℝ → ℝ) :
    draw S y c (fun x => a*f x) = a*draw S y c f := by
  simp only [draw,mul_sum]
  exact sum_congr rfl fun i _ => by ring

private theorem draw_const (S : Finset α) (y : α → ℝ) {c : ℝ}
    (norm : c*powerSum y S 2 = 1) (a : ℝ) : draw S y c (fun _ => a) = a := by
  simp only [draw,←sum_mul,←mul_sum]
  change (c*powerSum y S 2)*a = a
  rw [norm,one_mul]

def eval (g : Fin 7 → ℝ) (x : ℝ) : ℝ :=
  g 0+g 1*x+g 2*x^2+g 3*x^3+g 4*x^4+g 5*x^5+g 6*x^6

/-- The single-variable quartic left after averaging a sextic. -/
def quartic (m s : ℕ) (g : Fin 7 → ℝ) (z : ℝ) : ℝ :=
  let c := varianceCoeff m s
  let h := fourthCoeff m s
  let j := jCoeff m s
  (g 0+g 2+3*g 4*h/c+15*g 6*h*j/c^2) +
    (g 3*skew m s 1+10*g 5*(h/c)*skew m s 2)*z +
    (g 4*(1-6*h)+5*g 6*(h/c)*(5-26*j))*z^2 +
    (g 5*(skew m s 1-12*h*skew m s 2))*z^3 +
    (g 6*(1-30*h+120*h*j))*z^4

def drawVariance (S : Finset α) (y : α → ℝ) (c : ℝ) : ℝ :=
  draw S y c (fun z => z^2) - (draw S y c id)^2

theorem drawVariance_nonneg (S : Finset α) (y : α → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (h : c*powerSum y S 2 = 1) : 0 ≤ drawVariance S y c := by
  let a := draw S y c id
  have pos : 0 ≤ draw S y c (fun z => z^2 + (-2*a)*id z + a^2) := by
    apply sum_nonneg
    intro i _
    exact mul_nonneg (mul_nonneg hc (sq_nonneg _)) (by dsimp; nlinarith only [sq_nonneg (y i - a)])
  rw [draw_add,draw_add,draw_mul,draw_const S y h] at pos
  change 0 ≤ _ - a^2
  change 0 ≤ _ + (-2*a)*a + a^2 at pos
  linarith

/-- Exact sextic-to-quartic reduction under a physical uniform sample. -/
theorem variance_identity_six (S : Finset α) (y : α → ℝ) (s : ℕ) (g : Fin 7 → ℝ)
    (hm : 6 ≤ S.card) (hs : s ≤ S.card) (centered : ∑ i ∈ S, y i = 0)
    (norm : varianceCoeff S.card s * powerSum y S 2 = 1) :
    let c := varianceCoeff S.card s
    let h := fourthCoeff S.card s
    let j := jCoeff S.card s
    average S s (fun T => eval g (∑ i ∈ T, y i)) =
      draw S y c (quartic S.card s g) - 10*g 6*(h/c)*(1-4*j)*drawVariance S y c := by
  dsimp only
  have hc : varianceCoeff S.card s ≠ 0 := fun h => by simp [h] at norm
  have p2 : powerSum y S 2 = 1/varianceCoeff S.card s := by
    field_simp; linarith
  have d1 : draw S y (varianceCoeff S.card s) id =
      varianceCoeff S.card s * powerSum y S 3 := by
    simpa using draw_pow S y (varianceCoeff S.card s) 1
  simp only [eval,average_add,average_mul,average_const S s hs,
    first_moment y S s (by omega) hs centered,second_moment y S s (by omega) hs centered,
    MMS37.Population.third_moment y S s (by omega) hs centered,
    fourth_moment y S s (by omega) hs centered, fifth_moment S y s hm hs centered,
    sixth_moment S y s hm hs centered]
  have dlin (a : ℝ) : draw S y (varianceCoeff S.card s) (HMul.hMul a) =
      a*(varianceCoeff S.card s * powerSum y S 3) :=
    (draw_mul S y (varianceCoeff S.card s) a id).trans (congrArg (a*·) d1)
  unfold quartic drawVariance
  simp only [draw_add,draw_mul,draw_const S y norm,draw_pow,d1,dlin,Nat.reduceAdd]

  rw [p2]
  rw [show ((S.card:ℝ)-2*s)/(S.card-2) = skew S.card s 1 by simp [skew]]
  field_simp [hc]
  <;> ring


/-- For a nonpositive sextic leading coefficient, discarding the variance term
gives the lower expectation used by the omission test. -/
theorem quartic_le_sextic_six (S : Finset α) (y : α → ℝ) (s : ℕ) (g : Fin 7 → ℝ)
    (hm : 6 ≤ S.card) (hs : s ≤ S.card) (centered : ∑ i ∈ S, y i = 0)
    (norm : varianceCoeff S.card s * powerSum y S 2 = 1)
    (hc : 0 ≤ varianceCoeff S.card s) (hh : 0 ≤ fourthCoeff S.card s)
    (hj : 4*jCoeff S.card s ≤ 1) (hg : g 6 ≤ 0) :
    draw S y (varianceCoeff S.card s) (quartic S.card s g) ≤
      average S s (fun T => eval g (∑ i ∈ T, y i)) := by
  rw [variance_identity_six S y s g hm hs centered norm]
  have h := drawVariance_nonneg S y hc norm
  have hprod := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ) ≤ 10) hg) (div_nonneg hh hc)) (sub_nonneg.mpr hj)) h
  linarith only [hprod]

/-- A quartic bound on the population support controls the actual branch
probability, with ties counted as wins. -/
theorem branch_of_quartic (S : Finset α) (y : α → ℝ) (s : ℕ) (g : Fin 7 → ℝ)
    (hm : 6 ≤ S.card) (hs : s ≤ S.card) (centered : ∑ i ∈ S, y i = 0)
    (norm : varianceCoeff S.card s * powerSum y S 2 = 1)
    (hc : 0 ≤ varianceCoeff S.card s) (hh : 0 ≤ fourthCoeff S.card s)
    (hj : 4*jCoeff S.card s ≤ 1) (hg : g 6 ≤ 0) {q shift : ℝ}
    (quartic_bound : ∀ i ∈ S, q ≤ quartic S.card s g (y i))
    (indicator : ∀ z, eval g z ≤ (if 0 ≤ shift+z then 1 else 0)) :
    q ≤ MMS37.Population.branchProb S s y shift := by
  rw [MMS37.Population.branchProb_eq_average]
  calc
    q = draw S y (varianceCoeff S.card s) (fun _ => q) := (draw_const S y norm q).symm
    _ ≤ draw S y (varianceCoeff S.card s) (quartic S.card s g) :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (quartic_bound i hi) (mul_nonneg hc (sq_nonneg _))
    _ ≤ _ := quartic_le_sextic_six S y s g hm hs centered norm hc hh hj hg
    _ ≤ _ := average_mono (fun T _ => indicator (∑ i ∈ T, y i))

end
end MMSFormal.Edition24.Sextic
