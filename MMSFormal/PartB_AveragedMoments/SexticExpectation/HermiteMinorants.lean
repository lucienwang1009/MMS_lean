import MMSFormal.PartB_AveragedMoments.SexticExpectation.VarianceIdentity
import MMSFormal.PartC_ExactVerification.PolynomialSigns.SignPolynomial

namespace MMSFormal.Edition24.Sextic
open MMSFormal.Certificates.SignPolynomial
open private plus_eval times_eval from MMSFormal.PartC_ExactVerification.PolynomialSigns.SignPolynomial

namespace Hermite

private def opsQ : Ops ℚ := ⟨0,Int.cast,(·+·),(·*·), fun a => decide (0 ≤ a)⟩
private theorem soundQ : Sound opsQ (Rat.cast : ℚ → ℝ) where
  zero := by simp [opsQ]
  const a := by simp [opsQ]
  add a b := Rat.cast_add _ _
  mul a b := Rat.cast_mul _ _
  pos a h := by exact_mod_cast (of_decide_eq_true h : 0 ≤ a)

private abbrev poly := List ℚ
private def val (p : poly) (x : ℝ) : ℝ := horner (Rat.cast : ℚ → ℝ) x p
private abbrev add (p q : poly) := plus opsQ.add p q
private abbrev mul (p q : poly) := times opsQ q p
private def comp (v : poly) : poly → poly
  | [] => []
  | a::cs => add [a] (mul v (comp v cs))

private theorem add_val (p q : poly) (x : ℝ) :
    val (add p q) x = val p x + val q x := plus_eval soundQ x p q
private theorem mul_val (p q : poly) (x : ℝ) :
    val (mul p q) x = val p x * val q x := times_eval soundQ x p q
private theorem comp_val (p v : poly) (x : ℝ) :
    val (comp v p) x = val p (val v x) := by
  induction p with
  | nil => rfl
  | cons a cs ih => rw [comp,add_val,mul_val,ih]; simp [val,horner]

private theorem positive {p : poly} (h : p.all opsQ.pos = true) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ val p t := (list_sound soundQ ht).pos p h

def coeffs (p : List ℚ) (i : Fin 7) : ℝ := (p.getD i.val 0 : ℚ)
private def seven (p : poly) : poly :=
  [p.getD 0 0,p.getD 1 0,p.getD 2 0,p.getD 3 0,p.getD 4 0,p.getD 5 0,p.getD 6 0]
private theorem seven_val (p : poly) (x : ℝ) : eval (coeffs p) x = val (seven p) x := by
  norm_num [coeffs,eval,seven,val,horner]; ring

/-- The cubic Hermite interpolant of the reciprocal of (x+w)(x+2)². -/
private def cubic (w b e : ℚ) : poly :=
  let P := fun x => (x+w)*(x+2)^2
  let f := fun x => 1/P x
  let fp := fun x => -((x+2)^2+2*(x+w)*(x+2))/(P x)^2
  let D := (f e-f b)/(e-b)
  let A := (D-fp b)/(e-b)
  let B := ((fp e-D)/(e-b)-A)/(e-b)
  add [f b] (mul [-b,1] (add [fp b] (mul [-b,1] (add [A] (mul [-e,1] [B])))))

def sextic (w b e : ℚ) : List ℚ :=
  mul [w,1] (mul [2,1] (mul [2,1] (cubic w b e)))

private def denominator (b e : ℚ) : poly := mul [-b,1] (mul [-b,1] (mul [-e,1] [-e,1]))
private def remainder (w b e : ℚ) : poly := add [1] (mul [-1] (sextic w b e))
private def quadratic (w b e : ℚ) : poly :=
  let r := remainder w b e
  let f := denominator b e
  let c₂ := r.getD 6 0
  let c₁ := r.getD 5 0-f.getD 3 0*c₂
  [r.getD 4 0-f.getD 3 0*c₁-f.getD 2 0*c₂,c₁,c₂]

/-- Exact polynomial factorization and signs of the translated remaining
factors on the two closed half-lines. -/
def test (w b e : ℚ) : Bool :=
  decide (seven (sextic w b e) = sextic w b e) &&
  decide (remainder w b e = mul (denominator b e) (quadratic w b e)) &&
  (comp [-w,-1] (cubic w b e)).all opsQ.pos && (comp [-w,1] (quadratic w b e)).all opsQ.pos

theorem minorant {w b e : ℚ} (pass : test w b e = true) (z : ℝ) :
    eval (coeffs (sextic w b e)) z ≤ (if 0 ≤ (w:ℝ)+z then 1 else 0) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨len,hfac⟩,left⟩,right⟩ := pass
  rw [seven_val,len]
  split_ifs with h
  · have hp := positive right h
    rw [comp_val] at hp
    have id : val [-w,1] ((w:ℝ)+z) = z := by simp [val,horner]
    rw [id] at hp
    have eq := congrArg (fun f => val f z) hfac
    simp only [remainder,denominator,mul_val,add_val] at eq
    simp [val,horner] at eq
    unfold val at hp ⊢
    nlinarith only [eq,mul_nonneg (mul_nonneg (sq_nonneg (z-b)) (sq_nonneg (z-e))) hp]
  · have ht : 0 ≤ -(w:ℝ)-z := by linarith
    have hp := positive left ht
    rw [comp_val] at hp
    have id : val [-w,-1] (-(w:ℝ)-z) = z := by simp [val,horner]
    rw [id] at hp
    unfold sextic
    simp only [mul_val]
    have nonpos := mul_nonpos_of_nonpos_of_nonneg (show (w:ℝ)+z ≤ 0 by linarith)
      (mul_nonneg (sq_nonneg (2+z)) hp)
    simpa [val,horner,pow_two,mul_assoc] using nonpos

end Hermite
end MMSFormal.Edition24.Sextic
