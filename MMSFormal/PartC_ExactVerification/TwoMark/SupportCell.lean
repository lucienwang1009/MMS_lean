import MMSFormal.PartA_TwoMarkedEntries.ConditionalBounds.SupportScaling
import MMSFormal.PartC_ExactVerification.PolynomialSigns.PackedSound
import MMSFormal.PartC_ExactVerification.PolynomialSigns.SignClosure

namespace MMSFormal.Certificates.LowerFour

open LargeRoot SignPolynomial MMSFormal.LowerBand

/-- One closed box in (M,D). All five certificates use the same enclosing
box for (k/n,1/n), without subdividing either sampling parameter. -/
structure Cell where
  mLo : ℚ
  mHi : ℚ
  dLo : ℚ
  dHi : ℚ
  row : WitnessRow

private def axis (lo hi : ℚ) (j : Fin 4) : Expr :=
  rational lo + .var j * rational (hi-lo)

def Cell.expression (c : Cell) (upper : Bool) : Expr :=
  gap capRat (axis (2/9) (1/4) 0) (axis 0 (1/45) 1) (axis c.mLo c.mHi 2)
    (axis c.dLo c.dHi 3) c.row upper

private def admissible : Witness → Bool
  | .contact a b => decide (0 < a ∧ 0 < b)
  | _ => true

private theorem admissible_valid (w : Witness) (h : admissible w = true) : w.valid := by
  cases w <;> simp_all [admissible,Witness.valid]

def Cell.check (c : Cell) : Bool :=
  (admissible c.row.neither && admissible c.row.minimumOnly &&
   admissible c.row.maximumOnly && admissible c.row.both) &&
  ((c.expression false).packedPass && (c.expression true).packedPass)

private theorem axis_val (lo hi : ℚ) (j : Fin 4) (x v z d : ℝ) :
    (axis lo hi j).val x v z d = (lo:ℝ)+(![x,v,z,d] j)*((hi:ℝ)-(lo:ℝ)) := by
  change (rational lo).val x v z d + ![x,v,z,d] j * (rational (hi-lo)).val x v z d = _
  simp only [rational_val,Rat.cast_sub]

private theorem Cell.endpoint_bound (c : Cell) (upper : Bool) {p t M D : ℝ}
    (pass : (c.expression upper).packedPass = true)
    (hp : 2/9 ≤ p ∧ p ≤ 1/4) (ht : 0 ≤ t ∧ t ≤ 1/45)
    (hm : (c.mLo:ℝ) ≤ M ∧ M ≤ (c.mHi:ℝ)) (hd : (c.dLo:ℝ) ≤ D ∧ D ≤ (c.dHi:ℝ)) :
    p ≤ endpointScore (fun j => (c.row.get j).quartic) (fun j => (capRat j:ℝ)) p t M D
      (if upper then supportA t M D else -supportB t M D) := by
  obtain ⟨x,hx,hx',ex⟩ := exists_unit_parameter hp.1 hp.2
  obtain ⟨v,hv,hv',ev⟩ := exists_unit_parameter ht.1 ht.2
  obtain ⟨z,hz,hz',ez⟩ := exists_unit_parameter hm.1 hm.2
  obtain ⟨d,hd',hd'',ed⟩ := exists_unit_parameter hd.1 hd.2
  have ep : (axis (2/9) (1/4) 0).val x v z d = p := by
    rw [axis_val,ex]; norm_num
  have et : (axis 0 (1/45) 1).val x v z d = t := by
    rw [axis_val,ev]; norm_num
  have em : (axis c.mLo c.mHi 2).val x v z d = M := by rw [axis_val]; exact ez.symm
  have eD : (axis c.dLo c.dHi 3).val x v z d = D := by rw [axis_val]; exact ed.symm
  have h := expr_nonnegative_cube _ (Expr.nonnegative_of_packed _ pass)
    ⟨hx,hx'⟩ ⟨hv,hv'⟩ ⟨hz,hz'⟩ ⟨hd',hd''⟩
  have hp₀ : 0 < p := by linarith [hp.1]
  have hp₁ : p < 1 := by linarith [hp.2]
  have ht₁ : t < 1/5 := by linarith [ht.2]
  simp only [Cell.expression,gap_val,ep,et,em,eD] at h
  rw [endpoint_scaled capRat p t M D c.row upper hp₀ hp₁ ht₁] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (scale_pos hp₀ hp₁ ht₁))

theorem Cell.bound (c : Cell) (pass : c.check = true) {α : Type*} [DecidableEq α] {n k : ℕ}
    (P : Population α n k) (hsep : 0 < P.M+P.D)
    (hM : (c.mLo:ℝ) ≤ P.M ∧ P.M ≤ (c.mHi:ℝ))
    (hD : (c.dLo:ℝ) ≤ P.D ∧ P.D ≤ (c.dHi:ℝ)) : (k:ℝ)/n ≤ P.F := by
  obtain ⟨η,ξ,m⟩ := population_moment_data P.toTwoMark hsep
  obtain ⟨⟨⟨⟨h00,h01⟩,h10⟩,h11⟩,hlo,hhi⟩ := by
    simpa only [Cell.check,Bool.and_eq_true] using pass
  have hv (j : Marks) : (c.row.get j).valid := by
    apply admissible_valid
    cases j <;> assumption
  have hminor : ValidMinorants (fun j => (c.row.get j).quartic) :=
    fun j => ⟨Witness.minorant (hv j),Witness.leading_nonpos (hv j)⟩
  obtain ⟨hp,ht⟩ := P.sampling_bounds
  exact m.bound_of_endpoints _ hminor (fun j => (capRat j:ℝ))
    (by intro j; cases j <;> norm_num [capRat])
    (by intro j; have h := caps_of_pt (M:=P.M) (D:=P.D) hp.1 hp.2 ht.1 ht.2 j
        cases j <;> simpa [branchParameters,capRat] using h)
    (c.endpoint_bound false hlo hp ht hM hD)
    (c.endpoint_bound true hhi hp ht hM hD)

end MMSFormal.Certificates.LowerFour
