import MMSFormal.Part03Sampling.LowerBoundAtMean
import MMSFormal.Part03Sampling.Conditioning.OneMarkPopulation
import MMSFormal.Part02MainResults.Propagation

namespace MMSFormal.Complement
open Finset MMS.Sampling MMS37.Population MMSFormal.OneMark

/-- The sufficient scalar comparison for a positive or a negative marked
coordinate of magnitude C, in the normalization of its own sample. -/
def dominantTest (m k : ℕ) (C T : ℝ) (b : Bool) : Prop :=
  let j := if b then k-1 else k
  let mass := if b then (k:ℝ)/m else 1-(k:ℝ)/m
  let gain := if b then ((m:ℝ)-k)/(m-1) else (k:ℝ)/(m-1)
  T * (varianceCoeff (m-1) j * energy m k C) ≤ (mass-T)*(gain*C)^2

private theorem branch_of_test {α : Type*} [DecidableEq α] {m k : ℕ} {z F C T : ℝ}
    (f : ResidualFrame α m k z F) (b : Bool) (hk : 0 < k) (hm : k < m) (hm' : 3 ≤ m)
    (hC : 0 < C) (hT : 0 ≤ T)
    (large : C ≤ if b then z else -z)
    (massT : T ≤ if b then (k:ℝ)/m else 1-(k:ℝ)/m)
    (test : dominantTest m k C T b) : T ≤ F := by
  let j := if b then k-1 else k
  let p := (k:ℝ)/m
  let mass := if b then p else 1-p
  let gain := if b then ((m:ℝ)-k)/(m-1) else (k:ℝ)/(m-1)
  let d := mean m k z b
  let w := varianceCoeff (m-1) j * energy m k z
  have card := f.card_eq
  have hpos : (0:ℝ) < k := by exact_mod_cast hk
  have hmk : (k:ℝ) < m := by exact_mod_cast hm
  have M : (3:ℝ) ≤ m := by exact_mod_cast hm'
  have M₁ : 0 < (m:ℝ)-1 := by linarith
  have M₂ : 0 < (m:ℝ)-2 := by linarith
  have p0 : 0 ≤ p := by dsimp [p]; positivity
  have p1 : p ≤ 1 := (div_le_one (by linarith)).mpr hmk.le
  have b0 : 0 ≤ mass := by cases b <;> simp [mass] <;> linarith
  have mT : 0 ≤ mass-T := sub_nonneg.mpr massT
  have gainpos : 0 < gain := by cases b <;> simp [gain] <;> exact div_pos (by linarith) M₁
  have hncast : ((m-1:ℕ):ℝ) = (m:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ m),Nat.cast_one]
  have size : j ≤ f.s.card := by dsimp only [j]; cases b <;> simp <;> omega
  have dlarge : gain*C ≤ d := by
    have h := mul_le_mul_of_nonneg_left large gainpos.le
    apply h.trans_eq
    cases b <;> simp [d,mean,gain,hncast,Nat.cast_sub (by omega : 1 ≤ k)] <;> field_simp <;> ring
  have dp : 0 < d := (mul_pos gainpos hC).trans_le dlarge
  have zlarge : C^2 ≤ z^2 := by
    cases b with
    | false =>
      have e : C ≤ -z := large
      have q := sq_le_sq' (by linarith : -(-z) ≤ C) e
      simpa using q
    | true => exact sq_le_sq' (by simpa using (show -z ≤ C by linarith [show C ≤ z from large])) large
  have ce : 0 ≤ varianceCoeff (m-1) j := by
    have J : (j:ℝ) ≤ ((m-1:ℕ):ℝ) := by exact_mod_cast (card ▸ size : j ≤ m-1)
    unfold varianceCoeff
    rw [hncast] at J ⊢
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr J)) (mul_nonneg M₁.le (by linarith))
  have ez : energy m k z ≤ energy m k C := by
    unfold energy
    linarith only [zlarge,div_le_div_of_nonneg_right zlarge (Nat.cast_nonneg (m-1))]
  have test' : T*w ≤ (mass-T)*d^2 := calc
    _ ≤ T*(varianceCoeff (m-1) j * energy m k C) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ez ce) hT
    _ ≤ (mass-T)*(gain*C)^2 := test
    _ ≤ _ := mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith [mul_nonneg gainpos.le hC.le]) dlarge) mT
  have second := second_moment f.y f.s j (by omega) size f.centered
  rw [card,f.norm_eq] at second
  have w0 : 0 ≤ w := by dsimp [w]; rw [← second]; exact average_nonneg fun _ _ => sq_nonneg _
  have can := MMS37.Branch.cantelli_lower f.s j size (fun I => ∑ i ∈ I, f.y i) dp w0
    (first_moment f.y f.s j (by omega) size f.centered) second
  have hs : T ≤ mass*(d^2/(d^2+w)) := by
    rw [←mul_div_assoc,le_div_iff₀ (add_pos_of_pos_of_nonneg (sq_pos_of_pos dp) w0)]
    linarith only [test']
  have win : T ≤ mass*branchProb f.s j f.y d := hs.trans (mul_le_mul_of_nonneg_left can b0)
  rw [f.success_eq]
  cases b with
  | false => exact win.trans (le_add_of_nonneg_right (mul_nonneg p0 (branchProb_nonneg ..)))
  | true => exact win.trans (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr p1) (branchProb_nonneg ..)))

/-- A coordinate outside the centered box supplies the desired bound by itself.
Only the two rational inequalities at the box boundary are needed. -/
theorem outside_box {α : Type*} [DecidableEq α] (s : Finset α) (x : α → ℝ)
    {k : ℕ} {C T : ℝ} (hk : 0 < k) (hm : k < s.card) (hm' : 3 ≤ s.card)
    (center : ∑ i ∈ s, x i = 0) (unit : varianceCoeff s.card k * (∑ i ∈ s, x i^2) = 1)
    (hC : 0 < C) (hT : 0 ≤ T) (mT : T ≤ (k:ℝ)/s.card ∧ T ≤ 1-(k:ℝ)/s.card)
    (test : ∀ b, dominantTest s.card k C T b)
    (large : ∃ i ∈ s, C ≤ |x i|) : T ≤ success s k x := by
  obtain ⟨a,ha,ha'⟩ := large
  have ne : s.Nonempty := ⟨a,ha⟩
  obtain ⟨f,_⟩ := normalizedFrame s rfl x center unit hk hm a ha (s.inf' ne x) (s.sup' ne x)
    (fun i hi => ⟨s.inf'_le x hi,s.le_sup' x hi⟩)
  rcases le_total 0 (x a) with l | r
  · rw [abs_of_nonneg l] at ha'
    exact branch_of_test f true hk hm hm' hC hT ha' mT.1 (test true)
  · rw [abs_of_nonpos r] at ha'
    exact branch_of_test f false hk hm hm' hC hT ha' mT.2 (test false)

/-- A bounded, variance-one proof and two boundary tests extend to arbitrary
nonnegative-total complements, including constant complements. -/
theorem from_box {α : Type*} [DecidableEq α] (s : Finset α) (x : α → ℝ)
    {k : ℕ} {C T : ℝ} (hk : 0 < k) (hm : k < s.card) (hm' : 3 ≤ s.card)
    (hC : 0 < C) (hT : 0 ≤ T) (mT : T ≤ (k:ℝ)/s.card ∧ T ≤ 1-(k:ℝ)/s.card)
    (test : ∀ b, dominantTest s.card k C T b)
    (bound : ∀ y : α → ℝ, (∑ i ∈ s, y i) = 0 →
      varianceCoeff s.card k * (∑ i ∈ s, y i^2) = 1 →
      (∀ i ∈ s, -C ≤ y i ∧ y i ≤ C) → T ≤ success s k y)
    (total : 0 ≤ ∑ i ∈ s, x i) : T ≤ success s k x := by
  apply MMS.success_of_normalized s x hk hm (by linarith [mT.1,mT.2]) total
  intro y hz hu
  by_cases large : ∃ i ∈ s, C ≤ |y i|
  · exact outside_box s y hk hm hm' hz hu hC hT mT test large
  apply bound y hz hu
  intro i hi
  exact abs_le.mp (le_of_lt (lt_of_not_ge (fun h => large ⟨i,hi,h⟩)))

end MMSFormal.Complement
