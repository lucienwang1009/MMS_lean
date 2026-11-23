import MMSFormal.Part03Sampling.Conditioning.OneMarkPopulation
import MMSFormal.Part03Sampling.ConditionalBounds

namespace MMSFormal.OneMark
open Finset MMS.Sampling MMS37.Population

/-- The rational sufficient condition for discarding a large negative coordinate. -/
private theorem delete_polynomial {p t D : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2)
    (ht : 0 ≤ t) (ht' : t ≤ 1/3) (large : 1 ≤ D^2*p*(2-3*p)) :
    (1-p-t)*(1-t)^2 ≤ p*(1-p)*(2-3*p-3*t+4*p*t)*D^2 := by
  have c : 0 ≤ 1-p := by linarith
  have b : 0 ≤ 1-2*t := by linarith
  have e₁ : 1-p-t ≤ (1-p)*(1-t) := by nlinarith only [mul_nonneg hp ht]
  have e₂ : (1-t)^3 ≤ 1-2*t := by
    nlinarith only [mul_nonneg ht (show 0 ≤ 1-3*t by linarith),pow_nonneg ht 3]
  have e₃ : (1-2*t)*(2-3*p) ≤ 2-3*p-3*t+4*p*t := by
    nlinarith only [mul_nonneg ht (show 0 ≤ 1-2*p by linarith)]
  calc
    _ ≤ (1-p)*(1-t)*(1-t)^2 := mul_le_mul_of_nonneg_right e₁ (sq_nonneg _)
    _ = (1-p)*(1-t)^3 := by ring
    _ ≤ (1-p)*(1-2*t) := mul_le_mul_of_nonneg_left e₂ c
    _ ≤ (1-p)*(1-2*t)*(D^2*p*(2-3*p)) := le_mul_of_one_le_right (mul_nonneg c b) large
    _ = (p*(1-p)*D^2)*((1-2*t)*(2-3*p)) := by ring
    _ ≤ (p*(1-p)*D^2)*(2-3*p-3*t+4*p*t) :=
      mul_le_mul_of_nonneg_left e₃ (mul_nonneg (mul_nonneg hp c) (sq_nonneg D))
    _ = _ := by ring

private theorem delete_score {p t D : ℝ} (hp : 0 < p) (hp' : p ≤ 1/2)
    (ht : 0 ≤ t) (ht' : t ≤ 1/3) (large : 1 ≤ D^2*p*(2-3*p)) :
    p * ((p*(1-p-t)/((1-t)*(1-2*t))) * ((1-t)/(p*(1-p)) - D^2/(1-t)))
      ≤ (1-2*p)*(p*D/(1-t))^2 := by
  have a : 0 < 1-p := by linarith
  have b : 0 < 1-t := by linarith
  have c : 0 < 1-2*t := by linarith
  have sign := sub_nonneg.mpr (delete_polynomial hp.le hp' ht ht' large)
  have h := div_nonneg (mul_nonneg hp.le sign) (mul_nonneg (mul_nonneg a.le (sq_nonneg (1-t))) c.le)
  apply sub_nonneg.mp
  convert h using 1 <;> field_simp [a.ne',b.ne',c.ne',hp.ne'] <;> ring

variable {α : Type*} [DecidableEq α] {n k : ℕ}

/-- Omitting one minimum already supplies the target fraction on the large-negative exit. -/
theorem negative_exit (P : TwoMark.Population α n k) (hD : 0 < P.D)
    (large : 1 ≤ P.D^2*((k:ℝ)/n)*(2-3*((k:ℝ)/n))) : (k:ℝ)/n ≤ P.F := by
  let p := (k:ℝ)/n
  let t := (1:ℝ)/n
  have hk := P.rank
  have hn := P.four
  have nr : (8:ℝ) < n := by exact_mod_cast (show 8 < n by omega)
  have nk : (k:ℝ) < n := by exact_mod_cast (show k < n by omega)
  have npos : 0 < (n:ℝ) := by linarith
  have kpos : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hp : 0 < p := div_pos kpos npos
  have hp' : p ≤ 1/2 := (div_le_iff₀ npos).mpr (by
    have h : 4*(k:ℝ) < n := by exact_mod_cast hn
    linarith)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : t ≤ 1/3 := (div_le_iff₀ npos).mpr (by linarith)
  have nn : (n:ℝ)-1 ≠ 0 := by linarith
  have nn' : (n:ℝ)-2 ≠ 0 := by linarith
  have cn : (n:ℝ)-(k:ℝ) ≠ 0 := by linarith
  obtain ⟨f,_⟩ := minimumFrame P
  let d := mean n k (-P.D) false
  let w := varianceCoeff f.s.card k * powerSum f.y f.s 2
  have nc := f.card_eq
  have cast₁ : ((n-1:ℕ):ℝ) = (n:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  have hd : d = p*P.D/(1-t) := by
    dsimp [d,mean,p,t]
    rw [cast₁]
    field_simp [nn,npos.ne'] <;> ring
  have hw : w = p*(1-p-t)/((1-t)*(1-2*t))*((1-t)/(p*(1-p))-P.D^2/(1-t)) := by
    dsimp only [w]
    rw [nc,f.norm_eq,energy]
    simp only [varianceCoeff,cast₁,neg_sq]
    dsimp [p,t]
    field_simp [nn,nn',cn,npos.ne',kpos.ne',show (n:ℝ)-1-1 ≠ 0 by linarith] <;> ring
  have h2 := second_moment f.y f.s k (by omega) (by omega) f.centered
  have w0 : 0 ≤ w := by
    dsimp only [w]
    rw [← h2]
    exact average_nonneg (fun _ _ => sq_nonneg _)
  have dpos : 0 < d := hd ▸ div_pos (mul_pos hp hD) (by linarith)
  have hcan := MMS37.Branch.cantelli_lower f.s k (by omega) (fun I => ∑ i ∈ I, f.y i)
    dpos w0 (first_moment f.y f.s k (by omega) (by omega) f.centered) h2
  have ws : p*w ≤ (1-2*p)*d^2 := by rw [hd,hw]; exact delete_score hp hp' ht ht' large
  have denom : 0 < d^2+w := add_pos_of_pos_of_nonneg (sq_pos_of_pos dpos) w0
  have prob : p ≤ (1-p)*(d^2/(d^2+w)) := by
    rw [←mul_div_assoc,le_div_iff₀ denom]
    linarith only [ws]
  change p ≤ P.F
  rw [f.success_eq]
  have rest := mul_nonneg hp.le (branchProb_nonneg f.s (k-1) f.y (mean n k (-P.D) true))
  exact prob.trans ((mul_le_mul_of_nonneg_left hcan (by linarith : 0 ≤ 1-p)).trans (le_add_of_nonneg_right rest))

/-- The deletion threshold is monotone in the density on the starting strip. -/
private theorem large_of_box {p a D b : ℝ} (ha : 0 ≤ a) (hap : a ≤ p)
    (hp : p ≤ 1/4) (hb : 0 ≤ b) (hbD : b ≤ D)
    (test : 1 ≤ b^2*a*(2-3*a)) : 1 ≤ D^2*p*(2-3*p) := by
  have mono : a*(2-3*a) ≤ p*(2-3*p) := by
    have := mul_nonneg (sub_nonneg.mpr hap) (show 0 ≤ 2-3*(p+a) by linarith)
    nlinarith only [this]
  calc
    1 ≤ b^2*(a*(2-3*a)) := by linarith only [test]
    _ ≤ D^2*(p*(2-3*p)) := mul_le_mul (by nlinarith only [sq_le_sq' (by linarith) hbD])
      mono (mul_nonneg ha (by linarith)) (sq_nonneg D)
    _ = _ := by ring

theorem negative_lower (P : TwoMark.Population α n k) (hp : 2/9 ≤ (k:ℝ)/n)
    (hD : 46/25 ≤ P.D) : (k:ℝ)/n ≤ P.F := by
  have hk := P.rank
  have hn := P.four
  have hp' : (k:ℝ)/n ≤ 1/4 := (div_le_iff₀ (by exact_mod_cast (show 0 < n by omega))).mpr (by
    have h : 4*(k:ℝ) < n := by exact_mod_cast hn
    linarith)
  exact negative_exit P (by linarith) (large_of_box (by norm_num) hp hp' (by norm_num) hD (by norm_num))

theorem negative_strip (P : TwoMark.Population α n k) (hnk : n ≤ 5*k)
    (hD : 189/100 ≤ P.D) : (k:ℝ)/n ≤ P.F := by
  have hk := P.rank
  have hn := P.four
  have npos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h₄ : 4*(k:ℝ) < n := by exact_mod_cast hn
  have h₅ : (n:ℝ) ≤ 5*k := by exact_mod_cast hnk
  have hp : 1/5 ≤ (k:ℝ)/n := (le_div_iff₀ npos).mpr (by linarith)
  have hp' : (k:ℝ)/n ≤ 1/4 := (div_le_iff₀ npos).mpr (by linarith)
  exact negative_exit P (by linarith) (large_of_box (by norm_num) hp hp' (by norm_num) hD (by norm_num))

end MMSFormal.OneMark
