import MMSFormal.Part04LargeEntries.DominantComplement
import MMSFormal.PartC_ExactVerification.TwoMark.SupportCell
import MMSFormal.PartC_ExactVerification.Archive.TwelveArchive

namespace MMSFormal.Complement
open MMS.Sampling OneMark Certificates.LargeRoot Certificates.LowerFour Certificates.SignPolynomial
open MomentTwelve.Archive
open private axis axis_val from MMSFormal.PartC_ExactVerification.TwoMark.SupportCell
open private val_add val_sub val_mul val_pow val_nat from MMSFormal.PartC_ExactVerification.TwoMark.SupportPolynomial

private def gap {R : Type} [OfNat R 1] [OfNat R 2] [Sub R] [Mul R] [HPow R ℕ R]
    (p t C beta : R) (b : Bool) : R :=
  let j := if b then p-t else p
  let mass := if b then p else 1-p
  let gain := if b then 1-p else p
  p*(1-p)*(1-2*t)*(mass-beta*p)*(gain*C)^(2:ℕ) -
    beta*p*j*(1-t-j)*((1-t)^(2:ℕ)-C^(2:ℕ)*p*(1-p))

private theorem gap_suffices (m k : ℕ) (hk : 0 < k) (hm : k < m) (h₃ : 3 ≤ m)
    (C beta : ℝ) (b : Bool) (h : 0 ≤ gap ((k:ℝ)/m) (1/(m:ℝ)) C beta b) :
    dominantTest m k C (beta*((k:ℝ)/m)) b := by
  let p := (k:ℝ)/m
  let t := 1/(m:ℝ)
  have M : (3:ℝ) ≤ m := by exact_mod_cast h₃
  have K : (0:ℝ) < k := by exact_mod_cast hk
  have NK : (k:ℝ) < m := by exact_mod_cast hm
  have mp : (0:ℝ) < m := by linarith
  have pp : 0 < p := div_pos K mp
  have p1 : 0 < 1-p := sub_pos.mpr ((div_lt_one mp).mpr NK)
  have tp : t ≤ 1/3 := (div_le_iff₀ mp).mpr (by linarith)
  let fac := p*(1-p)*(1-t)^2*(1-2*t)
  have fp : 0 < fac := mul_pos (mul_pos (mul_pos pp p1) (sq_pos_of_pos (by linarith))) (by linarith)
  let j := if b then k-1 else k
  let mass := if b then p else 1-p
  let gain := if b then ((m:ℝ)-k)/(m-1) else (k:ℝ)/(m-1)
  have eq : gap p t C beta b = fac*((mass-beta*p)*(gain*C)^2 -
      beta*p*(varianceCoeff (m-1) j * OneMark.energy m k C)) := by
    have ck : ((k-1:ℕ):ℝ) = (k:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ k),Nat.cast_one]
    have cm : ((m-1:ℕ):ℝ) = (m:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
    have h₁ : (m:ℝ)-1 ≠ 0 := by linarith
    have h₂ : (m:ℝ)-1-1 ≠ 0 := by linarith
    have h₃' : (m:ℝ)-(k:ℝ) ≠ 0 := by linarith
    cases b <;> simp only [gap,fac,mass,gain,j,p,t,varianceCoeff,OneMark.energy,cm,ck,Bool.false_eq_true,
      if_false,if_true] <;> field_simp [mp.ne',K.ne',h₁,h₂,h₃'] <;> ring
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (eq ▸ h) fp)

structure Box where
  row : BandRow
  tHi : ℚ

private def expression (c : Box) (b : Bool) : Expr :=
  gap (axis c.row.pLo c.row.pHi 0) (axis 0 c.tHi 1) (rational c.row.hi) (rational c.row.multiplier) b

def boxes : List Box := [⟨complementMiddle,1/32⟩,⟨complementLower1,1/27⟩,
  ⟨complementLower2,1/27⟩,⟨complementLower3,1/27⟩]

private def valid (c : Box) : Bool :=
  decide (0 < c.row.hi ∧ c.row.lo = -c.row.hi ∧ 0 ≤ c.row.multiplier ∧ c.row.multiplier ≤ 1 ∧
    c.row.pHi ≤ 1/2) && (expression c false).packedPass && (expression c true).packedPass

private theorem boxes_valid : boxes.all valid = true := by decide +kernel

theorem box_tests (c : Box) (hc : c ∈ boxes) {m k : ℕ} (hk : 0 < k) (hm : k < m) (hm' : 3 ≤ m)
    (hp : (c.row.pLo:ℝ) ≤ (k:ℝ)/m ∧ (k:ℝ)/m ≤ c.row.pHi) (ht : (1:ℝ)/m ≤ c.tHi) :
    ∀ b, dominantTest m k c.row.hi ((c.row.multiplier:ℝ)*((k:ℝ)/m)) b := by
  intro b
  have ok := List.all_eq_true.mp boxes_valid c hc
  simp only [valid,Bool.and_eq_true] at ok
  have pass : (expression c b).packedPass = true := by
    cases b with
    | false => exact ok.1.2
    | true => exact ok.2
  obtain ⟨x,hx,hx',ex⟩ := exists_unit_parameter hp.1 hp.2
  obtain ⟨v,hv,hv',ev⟩ := exists_unit_parameter (by positivity : (0:ℝ) ≤ 1/(m:ℝ)) ht
  have px : (axis c.row.pLo c.row.pHi 0).val x v 0 0 = (k:ℝ)/m := by rw [axis_val]; exact ex.symm
  have tv : (axis 0 c.tHi 1).val x v 0 0 = 1/(m:ℝ) := by rw [axis_val]; simpa using ev.symm
  have sign := expr_nonnegative_cube _ (Expr.nonnegative_of_packed _ pass)
    ⟨hx,hx'⟩ ⟨hv,hv'⟩ (by norm_num : 0 ≤ (0:ℝ) ∧ (0:ℝ) ≤ 1) (by norm_num : 0 ≤ (0:ℝ) ∧ (0:ℝ) ≤ 1)
  apply gap_suffices m k hk hm hm' _ _ b
  cases b <;> simpa only [expression,gap,Bool.false_eq_true,if_false,if_true,val_add,val_sub,val_mul,
    val_pow,rational_val,val_nat 1,val_nat 2,px,tv,Nat.cast_one,Nat.cast_ofNat] using sign

/-- A continuous bounded-complement certificate extends to every positive-total
complement of its size, for use after a loss in the first disjoint sample. -/
theorem box_probability {α : Type*} [DecidableEq α] (c : Box) (hc : c ∈ boxes)
    (S : Finset α) (x : α → ℝ) {k : ℕ} (hk : 0 < k) (hm : k < S.card) (hm' : 3 ≤ S.card)
    (hp : (c.row.pLo:ℝ) ≤ (k:ℝ)/S.card ∧ (k:ℝ)/S.card ≤ c.row.pHi) (ht : (1:ℝ)/S.card ≤ c.tHi)
    (bound : ∀ y : α → ℝ, (∑ i ∈ S, y i) = 0 →
        varianceCoeff S.card k * (∑ i ∈ S, y i^2) = 1 →
        (∀ i ∈ S, (c.row.lo:ℝ) ≤ y i ∧ y i ≤ c.row.hi) →
        (c.row.multiplier:ℝ)*((k:ℝ)/S.card) ≤ success S k y)
    (total : 0 ≤ ∑ i ∈ S, x i) : (c.row.multiplier:ℝ)*((k:ℝ)/S.card) ≤ success S k x := by
  have ok := List.all_eq_true.mp boxes_valid c hc
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨cap,lo,b0,b1,p1⟩,_⟩,_⟩ := ok
  have cpos : (0:ℝ) < c.row.hi := by exact_mod_cast cap
  have nonneg : (0:ℝ) ≤ c.row.multiplier := by exact_mod_cast b0
  have beta : (c.row.multiplier:ℝ) ≤ 1 := by exact_mod_cast b1
  have ph : (c.row.pHi:ℝ) ≤ 1/2 := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr p1
  have rho : (0:ℝ) ≤ (k:ℝ)/S.card := by positivity
  have M := mul_le_of_le_one_left rho beta
  apply from_box S x hk hm hm' cpos (mul_nonneg nonneg rho) ⟨M,by linarith [hp.2]⟩
    (box_tests c hc hk hm hm' hp ht) _ total
  intro y h₀ h₁ h₂
  apply bound y h₀ h₁
  intro i h
  rw [lo,Rat.cast_neg]
  exact h₂ i h

end MMSFormal.Complement
