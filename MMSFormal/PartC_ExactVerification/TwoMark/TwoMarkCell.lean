import MMSFormal.PartA_TwoMarkedEntries.ConditionalBounds.SupportScaling
import MMSFormal.PartC_ExactVerification.PolynomialSigns.PackedSound
import MMSFormal.PartC_ExactVerification.PolynomialSigns.SignClosure

namespace MMSFormal.TwoMark
open Certificates Certificates.LowerFour Certificates.LargeRoot Certificates.SignPolynomial

/-- Physical box for the sampling density, inverse population size and two marked extrema. -/
structure Box where
  pLo : ℚ
  pHi : ℚ
  tLo : ℚ
  tHi : ℚ
  mLo : ℚ
  mHi : ℚ
  dLo : ℚ
  dHi : ℚ

def axis (lo hi : ℚ) (i : Fin 4) : Expr :=
  if lo = hi then rational lo else rational lo + .var i * rational (hi-lo)

private theorem axis_val (lo hi : ℚ) (i : Fin 4) (x v z d : ℝ) :
    (axis lo hi i).val x v z d = (lo:ℝ) + ![x,v,z,d] i * ((hi:ℝ)-(lo:ℝ)) := by
  unfold axis
  split
  · rename_i h; subst hi; simp [rational_val]
  · change (rational lo).val x v z d + ![x,v,z,d] i * (rational (hi-lo)).val x v z d = _
    simp only [rational_val,Rat.cast_sub]

def Box.circuit (b : Box) (f : Expr → Expr → Expr → Expr → Expr) :=
  f (axis b.pLo b.pHi 0) (axis b.tLo b.tHi 1) (axis b.mLo b.mHi 2) (axis b.dLo b.dHi 3)

/-- A successful coefficient test is nonnegative throughout the closed physical box.
On a fixed-size slice either sampling axis may consist of a single rational point. -/
theorem Box.nonneg (b : Box) (f : Expr → Expr → Expr → Expr → Expr)
    (g : ℝ → ℝ → ℝ → ℝ → ℝ)
    (sound : ∀ P T M D : Expr, ∀ x v z d : ℝ, (f P T M D).val x v z d =
      g (P.val x v z d) (T.val x v z d) (M.val x v z d) (D.val x v z d))
    (pass : (b.circuit f).packedPass = true) {p t M D : ℝ}
    (hp : (b.pLo:ℝ) ≤ p ∧ p ≤ (b.pHi:ℝ)) (ht : (b.tLo:ℝ) ≤ t ∧ t ≤ (b.tHi:ℝ))
    (hm : (b.mLo:ℝ) ≤ M ∧ M ≤ (b.mHi:ℝ)) (hd : (b.dLo:ℝ) ≤ D ∧ D ≤ (b.dHi:ℝ)) :
    0 ≤ g p t M D := by
  obtain ⟨x,hx,hx',ex⟩ := exists_unit_parameter hp.1 hp.2
  obtain ⟨v,hv,hv',ev⟩ := exists_unit_parameter ht.1 ht.2
  obtain ⟨z,hz,hz',ez⟩ := exists_unit_parameter hm.1 hm.2
  obtain ⟨d,hd',hd'',ed⟩ := exists_unit_parameter hd.1 hd.2
  have H := expr_nonnegative_cube _ (Expr.nonnegative_of_packed _ pass)
    ⟨hx,hx'⟩ ⟨hv,hv'⟩ ⟨hz,hz'⟩ ⟨hd',hd''⟩
  simp only [Box.circuit,sound,axis_val] at H
  change 0 ≤ g ((b.pLo:ℝ)+x*((b.pHi:ℝ)-b.pLo)) ((b.tLo:ℝ)+v*((b.tHi:ℝ)-b.tLo))
    ((b.mLo:ℝ)+z*((b.mHi:ℝ)-b.mLo)) ((b.dLo:ℝ)+d*((b.dHi:ℝ)-b.dLo)) at H
  rwa [←ex,←ev,←ez,←ed] at H

structure Cell extends Box where
  c0 : ℚ
  c1 : ℚ
  c2 : ℚ
  row : WitnessRow

def Cell.cap (c : Cell) : Marks → ℚ
  | .neither => c.c0 | .both => c.c2 | _ => c.c1

def capMargin (r : ℚ) (j : ℕ) (p t : Expr) : Expr :=
  let s := p - rational j * t
  (rational r-1)*((1-4*t)*(1-5*t)) + 6*(s-t)*(1-2*t-s-t)

private theorem capMargin_val (r : ℚ) (j : ℕ) (p t : Expr) (x v z d : ℝ) :
    (capMargin r j p t).val x v z d =
      ((r:ℝ)-1)*((1-4*t.val x v z d)*(1-5*t.val x v z d)) +
        6*(p.val x v z d-(j:ℝ)*t.val x v z d-t.val x v z d)*
        (1-2*t.val x v z d-(p.val x v z d-j*t.val x v z d)-t.val x v z d) := by
  change ((rational r).val x v z d + -((1:Expr).val x v z d)) *
    ((((1:Expr).val x v z d)+ -(((4:Expr).val x v z d)*_))*
     (((1:Expr).val x v z d)+ -(((5:Expr).val x v z d)*_))) +
    (6:Expr).val x v z d * ((p.val x v z d + -((rational (j:ℚ)).val x v z d * t.val x v z d)) + -t.val x v z d) *
    (((((1:Expr).val x v z d)+ -(((2:Expr).val x v z d)*t.val x v z d)) +
    -(p.val x v z d + -((rational (j:ℚ)).val x v z d*t.val x v z d))) + -t.val x v z d) = _
  simp only [rational_val,Rat.cast_natCast]
  have num (a : ℕ) : (OfNat.ofNat a:Expr).val x v z d = a := by
    change ((a:ℤ):ℝ)/(max 1 1 : ℕ) = a
    simp
  simp only [num]; push_cast; ring

def witnessOK : Witness → Bool
  | .contact a b => decide (0 < a ∧ 0 < b)
  | _ => true

private theorem witness_valid (w : Witness) (h : witnessOK w = true) : w.valid := by
  cases w <;> simp_all [witnessOK,Witness.valid]

def Cell.check (c : Cell) : Bool :=
  let b := c.toBox
  let f := fun j => (b.circuit (fun p t _ _ => capMargin (c.cap j) j.count p t)).packedPass
  (decide (0 ≤ c.c0 ∧ 0 ≤ c.c1 ∧ 0 ≤ c.c2) && f .neither && f .minimumOnly && f .both) &&
    (witnessOK c.row.neither && witnessOK c.row.minimumOnly &&
     witnessOK c.row.maximumOnly && witnessOK c.row.both) &&
    (b.circuit (fun p t M D => gap c.cap p t M D c.row false)).packedPass &&
    (b.circuit (fun p t M D => gap c.cap p t M D c.row true)).packedPass

set_option maxHeartbeats 1200000 in
theorem Cell.bound (c : Cell) (pass : c.check = true) {α : Type*} [DecidableEq α] {n k : ℕ}
    (P : Population α n k) (hsep : 0 < P.M+P.D)
    (hp : (c.pLo:ℝ) ≤ (k:ℝ)/n ∧ (k:ℝ)/n ≤ (c.pHi:ℝ))
    (ht : (c.tLo:ℝ) ≤ 1/(n:ℝ) ∧ 1/(n:ℝ) ≤ (c.tHi:ℝ))
    (hM : (c.mLo:ℝ) ≤ P.M ∧ P.M ≤ (c.mHi:ℝ))
    (hD : (c.dLo:ℝ) ≤ P.D ∧ P.D ≤ (c.dHi:ℝ)) : (k:ℝ)/n ≤ P.F := by
  let p : ℝ := k/n
  let t : ℝ := 1/n
  have hn := P.four
  have hk := P.rank
  have hn₀ : (5:ℝ) < n := by exact_mod_cast (show 5 < n by omega)
  have hN : (0:ℝ) < n := by linarith
  have hp₀ : 0 < p := div_pos (by exact_mod_cast (show 0 < k by omega)) hN
  have hp₁ : p < 1 := (div_lt_one hN).2 (by exact_mod_cast (show k < n by omega))
  have ht₁ : t < 1/5 := (div_lt_div_iff₀ hN (by norm_num)).2 (by linarith)
  obtain ⟨⟨⟨⟨⟨⟨hc,cc0⟩,cc1⟩,cc2⟩,⟨⟨⟨w0,w1⟩,w2⟩,w3⟩⟩,left⟩,right⟩ := by
    simpa only [Cell.check,Bool.and_eq_true,decide_eq_true_eq] using pass
  have hv (j : Marks) : (c.row.get j).valid := by
    apply witness_valid
    cases j <;> assumption
  have hminor : ValidMinorants (fun j => (c.row.get j).quartic) :=
    fun j => ⟨Witness.minorant (hv j),Witness.leading_nonpos (hv j)⟩
  obtain ⟨η,ξ,m⟩ := population_moment_data P hsep
  apply m.bound_of_endpoints _ hminor (fun j => (c.cap j:ℝ))
  · intro j
    obtain ⟨a,b,d⟩ := hc
    cases j <;> dsimp [Cell.cap] <;> first | exact_mod_cast a | exact_mod_cast b | exact_mod_cast d
  · intro j
    have ok : (c.toBox.circuit (fun p t _ _ => capMargin (c.cap j) j.count p t)).packedPass = true := by
      cases j with
      | neither => exact cc0
      | minimumOnly | maximumOnly => exact cc1
      | both => exact cc2
    let g := fun (p t _ _ : ℝ) =>
      ((c.cap j:ℝ)-1)*((1-4*t)*(1-5*t))+6*(p-(j.count:ℝ)*t-t)*(1-2*t-(p-j.count*t)-t)
    have h := c.toBox.nonneg _ g (fun a b _ _ x y z d => capMargin_val _ _ a b x y z d)
      ok hp ht hM hD
    dsimp only [g] at h
    have den : 0 < (1-2*t-2*t)*(1-2*t-3*t) := mul_pos (by linarith) (by linarith)
    cases j <;> simp only [branchParameters,BranchParameters.rho] <;>
      rw [← mul_div_assoc] <;> apply sub_le_comm.mp <;> apply (le_div_iff₀ den).2 <;>
      dsimp [Marks.count] at h <;> push_cast at h <;> linarith only [h]
  all_goals
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ (scale_pos hp₀ hp₁ ht₁)
  all_goals
    let g := fun (u : Bool) (p t M D : ℝ) =>
      Marks.total (fun j => weightedTerm p t M D (endpointNum u t M D)
        (c.cap j:ℝ) j (Four.ofQuartic (c.row.get j).quartic)) - p*scoreScale p t
    have both (b : Bool)
        (ok : (c.toBox.circuit (fun p t M D => gap c.cap p t M D c.row b)).packedPass = true) :=
      c.toBox.nonneg _ (g b) (fun a t m d => gap_val c.cap a t m d c.row b) ok hp ht hM hD
  · have h := both false left
    dsimp only [g] at h
    rw [endpoint_scaled c.cap _ _ _ _ _ _ hp₀ hp₁ ht₁] at h
    exact h
  · have h := both true right
    dsimp only [g] at h
    rw [endpoint_scaled c.cap _ _ _ _ _ _ hp₀ hp₁ ht₁] at h
    exact h

end MMSFormal.TwoMark
