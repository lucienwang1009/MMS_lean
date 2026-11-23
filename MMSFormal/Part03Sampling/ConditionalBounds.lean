import MMSFormal.Part03Sampling.FiniteSampling
/-! Probability bounds for a uniform slice used in the size-37 two-mark certificate. -/
namespace MMS37.Branch
open Finset MMS MMS.Sampling
noncomputable section
variable {ι : Type*} [DecidableEq ι]

/-- A quartic with zero constant coefficient, in the same order as the leaf data. -/
structure Quartic where
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
  c4 : ℝ

def Quartic.val (q : Quartic) (x : ℝ) : ℝ :=
  x * (q.c1 + x * (q.c2 + x * (q.c3 + x*q.c4)))

def Quartic.bound (q : Quartic) (d w skew fourth : ℝ) : ℝ :=
  q.val d + (q.c2 + d*(3*q.c3 + 6*d*q.c4))*w +
    (q.c3 + 4*d*q.c4)*skew + q.c4*fourth

def sqQuartic (a b : ℝ) : Quartic := ⟨2*a, -(a^2+2*b), 2*a*b, -b^2⟩
def gamma (a b : ℝ) := 2*b*(2*b+a)/(3*b+a)
def contactNorm (a b : ℝ) := 1/(b*(a+b)^2*(gamma a b-b))
def contact (a b : ℝ) : Quartic :=
  let g := gamma a b
  let z := contactNorm a b
  ⟨z*g*a^2,z*(2*a*g-a^2),z*(g-2*a),-z⟩

theorem square_minorant {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x : ℝ) :
    (sqQuartic a b).val x ≤ (if 0 ≤ x then 1 else 0) := by
  have h : (sqQuartic a b).val x = 1-(1-a*x+b*x^2)^2 := by
    simp only [sqQuartic, Quartic.val]; ring
  rw [h]; split_ifs with hx
  · linarith only [sq_nonneg (1-a*x+b*x^2)]
  · have hs : 0 ≤ -(a*x)+b*x^2 :=
      add_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_ge hx)))
        (mul_nonneg hb (sq_nonneg x))
    nlinarith only [hs, sq_nonneg (-(a*x)+b*x^2)]

theorem gamma_gt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : b < gamma a b := by
  unfold gamma
  apply (lt_div_iff₀ (by positivity)).2
  nlinarith [sq_pos_of_pos hb, mul_pos ha hb]

theorem contact_minorant {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    (contact a b).val x ≤ (if 0 ≤ x then 1 else 0) := by
  have hg := gamma_gt ha hb
  have hgpos := sub_pos.mpr hg
  have hd : 0 < b*(a+b)^2*(gamma a b-b) := by positivity
  have eq : (contact a b).val x = (x*(x+a)^2*(gamma a b-x))/(b*(a+b)^2*(gamma a b-b)) := by
    simp only [contact, Quartic.val, contactNorm]
    ring
  rw [eq]; split_ifs with hx
  · apply (div_le_iff₀ hd).2
    have he : (3*b+a)*(b*(a+b)^2*(gamma a b-b) - x*(x+a)^2*(gamma a b-x)) =
        (x-b)^2*((a+b)^3 + (2*a^2+6*a*b+2*b^2)*x + (3*b+a)*x^2) := by
      unfold gamma
      field_simp [show 3*b+a ≠ 0 by positivity]; ring
    have hpos : 0 ≤ b*(a+b)^2*(gamma a b-b) - x*(x+a)^2*(gamma a b-x) := by
      apply nonneg_of_mul_nonneg_right (a := 3*b+a) _ (by positivity)
      rw [he]; positivity
    linarith only [hpos]
  · exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (le_of_not_ge hx) (sq_nonneg _)) (by linarith)) hd.le

theorem contact_lead {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : (contact a b).c4 ≤ 0 := by
  have := sub_pos.mpr (gamma_gt ha hb)
  simp only [contact,contactNorm]
  exact neg_nonpos.mpr (by positivity)

def win (s : Finset ι) (j : ℕ) (Y : Finset ι → ℝ) (d : ℝ) : ℝ :=
  average s j (fun t => if 0 ≤ d + Y t then 1 else 0)

theorem quartic_lower (s : Finset ι) (j : ℕ) (hj : j ≤ s.card) (Y : Finset ι → ℝ)
    (d w skew fourth : ℝ) (q : Quartic) (hminor : ∀ x, q.val x ≤ if 0 ≤ x then 1 else 0)
    (hlead : q.c4 ≤ 0) (h1 : average s j Y = 0)
    (h2 : average s j (fun t => Y t ^ 2) = w)
    (h3 : average s j (fun t => Y t ^ 3) = skew)
    (h4 : average s j (fun t => Y t ^ 4) ≤ fourth) :
    q.bound d w skew fourth ≤ win s j Y d := by
  let slope := q.c1 + 2*q.c2*d + 3*q.c3*d^2 + 4*q.c4*d^3
  let b2 := q.c2 + d*(3*q.c3+6*d*q.c4)
  let b3 := q.c3 + 4*d*q.c4
  have ex (t : Finset ι) : q.val (d+Y t) = q.val d + slope*Y t + b2*Y t^2 +
      b3*Y t^3 + q.c4*Y t^4 := by dsimp [Quartic.val,slope,b2,b3]; ring
  have he := average_mono (s := s) (j := j)
    (f := fun t => q.val (d+Y t)) (g := fun t => if 0 ≤ d + Y t then (1:ℝ) else 0)
    (fun t _ => hminor (d+Y t))
  simp_rw [ex] at he
  simp only [average_add,average_mul,average_const _ _ hj,h1,h2,h3,mul_zero,add_zero] at he
  exact le_trans (by unfold Quartic.bound; dsimp [b2,b3]; linarith only [mul_le_mul_of_nonpos_left h4 hlead]) he

/-- Positive-shift Cantelli. Using the closed event for wins includes ties. -/
theorem cantelli_lower (s : Finset ι) (j : ℕ) (hj : j ≤ s.card) (Y : Finset ι → ℝ)
    {d w : ℝ} (hd : 0 < d) (hw : 0 ≤ w) (h1 : average s j Y = 0)
    (h2 : average s j (fun t => Y t^2) = w) : d^2/(d^2+w) ≤ win s j Y d := by
  let N : ℝ := s.card.choose j
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Nat.choose_pos hj
  have hc : ((s.powersetCard j).card : ℝ) = N := by simp [N]
  have e1 : ∑ t ∈ s.powersetCard j, Y t = 0 := (div_eq_zero_iff.mp h1).resolve_right hN.ne'
  have e2 : ∑ t ∈ s.powersetCard j, Y t^2 = N*w := by
    have := (div_eq_iff hN.ne').mp h2
    simpa [mul_comm] using this
  have H := MMS.finiteCantelli (s.powersetCard j) Y (w := w) (d := d)
    (hc.symm ▸ hN) hd e1 (hc.symm ▸ e2)
  rw [hc] at H
  have bound : average s j (fun t => if Y t ≤ -d then 1 else 0) + win s j Y d ≥ 1 := by
    unfold win
    rw [← average_add]
    calc
      1 = average s j (fun _ => 1) := (average_const s j hj 1).symm
      _ ≤ _ := ?_
    apply average_mono
    intro t _; split_ifs <;> linarith
  change average s j (fun t => if Y t ≤ -d then 1 else 0) ≤ _ at H
  have id : d^2/(d^2+w) + w/(w+d^2) = 1 := by
    rw [add_comm w (d^2),← add_div,div_self (by positivity)]
  linarith

end
end MMS37.Branch
