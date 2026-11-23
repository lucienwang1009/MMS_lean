import MMSFormal.PartB_AveragedMoments.SexticExpectation.VarianceIdentity

namespace MMSFormal.Edition24.Sextic
open MMS.Sampling

/-- Increasing power coefficients of a univariate rational quartic. -/
structure Q4 where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  e : ℚ

namespace Q4

def val (p : Q4) (x : ℝ) : ℝ := p.a+p.b*x+p.c*x^2+p.d*x^3+p.e*x^4
def shift (p : Q4) (l s : ℚ) : Q4 :=
  ⟨p.a+p.b*l+p.c*l^2+p.d*l^3+p.e*l^4,
   s*(p.b+2*p.c*l+3*p.d*l^2+4*p.e*l^3),
   s^2*(p.c+3*p.d*l+6*p.e*l^2),s^3*(p.d+4*p.e*l),s^4*p.e⟩
private theorem shift_val (p : Q4) (l s : ℚ) (x : ℝ) :
    (p.shift l s).val x = p.val (l+s*x) := by simp [val,shift]; push_cast; ring

def positive (p : Q4) := decide (0 ≤ p.a ∧ 0 ≤ p.b ∧ 0 ≤ p.c ∧ 0 ≤ p.d ∧ 0 ≤ p.e)

private theorem coeffs {p : Q4} (h : p.positive = true) :
    (0:ℝ) ≤ p.a ∧ (0:ℝ) ≤ p.b ∧ (0:ℝ) ≤ p.c ∧ (0:ℝ) ≤ p.d ∧ (0:ℝ) ≤ p.e := by
  exact_mod_cast (of_decide_eq_true h : 0 ≤ p.a ∧ 0 ≤ p.b ∧ 0 ≤ p.c ∧ 0 ≤ p.d ∧ 0 ≤ p.e)

/-- Coefficients in the basis tⁱ(1-t)⁴⁻ⁱ on the closed unit interval. -/
def controls (p : Q4) : Q4 :=
  ⟨p.a,4*p.a+p.b,6*p.a+3*p.b+p.c,4*p.a+3*p.b+2*p.c+p.d,p.a+p.b+p.c+p.d+p.e⟩
private theorem controls_val (p : Q4) (t : ℝ) :
    p.val t =
    p.controls.a*(1-t)^4+p.controls.b*t*(1-t)^3+p.controls.c*t^2*(1-t)^2+
    p.controls.d*t^3*(1-t)+p.controls.e*t^4 := by
  simp [controls,val]; push_cast; ring

def strip (p : Q4) (l r : ℚ) := (p.shift l (r-l)).controls.positive

theorem strip_valid {p : Q4} {l r : ℚ} (h : p.strip l r = true) (strict : l < r)
    {x : ℝ} (hx : (l:ℝ) ≤ x) (hy : x ≤ r) : 0 ≤ p.val x := by
  let d := (r-l:ℚ)
  have hd : 0 < (d:ℝ) := by exact_mod_cast (sub_pos.mpr strict)
  let t := (x-l)/d
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx) hd.le
  have ht' : t ≤ 1 := (div_le_one hd).mpr (by dsimp [d]; push_cast; linarith)
  have hv : 0 ≤ 1-t := sub_nonneg.mpr ht'
  have identity : (l:ℝ)+d*t = x := by dsimp [t]; field_simp [hd.ne']; ring
  rw [←identity, ←shift_val, controls_val]
  obtain ⟨ha,hb,hc,hd',he⟩ := coeffs (p := (p.shift l d).controls) h
  positivity

theorem tail_valid {p : Q4} {l : ℚ} (h : (p.shift l (-1)).positive = true)
    {x : ℝ} (hx : x ≤ l) : 0 ≤ p.val x := by
  have ht : 0 ≤ l-x := sub_nonneg.mpr hx
  have e := shift_val p l (-1) (l-x)
  norm_num at e
  rw [←e]
  obtain ⟨ha,hb,hc,hd,he⟩ := coeffs h
  unfold val
  positivity

/-- The same four intervals and left tail cover every row of the fixed table. -/
def below (p : Q4) (U : ℚ) : Bool :=
  decide (0 < U) && (p.shift (-2) (-1)).positive && p.strip (-2) (-1) &&
  p.strip (-1) (-1/2) && p.strip (-1/2) 0 && p.strip 0 U

theorem below_valid {p : Q4} {U : ℚ} (h : p.below U = true) {x : ℝ} (hx : x ≤ U) :
    0 ≤ p.val x := by
  simp only [below,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hp,ht⟩,h1⟩,h2⟩,h3⟩,h4⟩ := h
  by_cases a : x ≤ (-2:ℚ)
  · exact tail_valid ht a
  by_cases b : x ≤ (-1:ℚ)
  · exact strip_valid h1 (by norm_num) (le_of_not_ge a) b
  by_cases c : x ≤ (-1/2:ℚ)
  · exact strip_valid h2 (by norm_num) (le_of_not_ge b) c
  by_cases d : x ≤ (0:ℚ)
  · exact strip_valid h3 (by norm_num) (le_of_not_ge c) d
  exact strip_valid h4 hp (le_of_not_ge d) hx

end Q4
end MMSFormal.Edition24.Sextic
