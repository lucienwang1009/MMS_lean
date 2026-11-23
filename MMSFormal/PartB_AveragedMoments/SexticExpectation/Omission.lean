import MMSFormal.PartB_AveragedMoments.SexticExpectation.VarianceIdentity
import MMSFormal.Part03Sampling.Conditioning.OneMarkPopulation

namespace MMSFormal.Edition24.Sextic
open Finset MMS.Sampling MMS37.Population OneMark

noncomputable section

variable {α : Type*} [DecidableEq α]

private theorem branch_scale (S : Finset α) (y : α → ℝ) (s : ℕ) (d : ℝ)
    {σ : ℝ} (hσ : 0 < σ) :
    branchProb S s (fun i => y i / σ) (d / σ) = branchProb S s y d := by
  unfold branchProb branchCount
  congr 1
  apply sum_congr rfl
  intro T _
  rw [←sum_div,←add_div]
  simp only [le_div_iff₀ hσ,zero_mul]

/-- Standardize an arbitrary physical branch. At zero energy all centered
entries vanish, including repeated zeros. -/
theorem scaled_branch (S : Finset α) (y : α → ℝ) (s : ℕ) (g : Fin 7 → ℝ)
    {d q w U : ℝ} (hm : 8 ≤ S.card) (hs : s ≤ S.card) (centered : ∑ i ∈ S, y i = 0)
    (hc : 0 < varianceCoeff S.card s) (hh : 0 ≤ fourthCoeff S.card s)
    (hj : 4*jCoeff S.card s ≤ 1) (hg : g 6 ≤ 0) (hd : 0 ≤ d) (hq : q ≤ 1)
    (minorant : ∀ z, eval g z ≤ (if 0 ≤ w+z then 1 else 0))
    (score : ∀ z ≤ U, q ≤ quartic S.card s g z)
    (scale : ∀ σ : ℝ, 0 < σ → σ^2 = varianceCoeff S.card s * powerSum y S 2 →
      w*σ ≤ d ∧ ∀ i ∈ S, y i ≤ U*σ) : q ≤ branchProb S s y d := by
  let H := powerSum y S 2
  have H0 : 0 ≤ H := sum_nonneg fun i _ => sq_nonneg (y i)
  rcases H0.eq_or_lt with hz | hH
  · have hy (i : α) (hi : i ∈ S) : y i = 0 := by
      have single : y i^2 ≤ H := single_le_sum (fun j (_ : j ∈ S) => sq_nonneg (y j)) hi
      nlinarith only [hz,single,sq_nonneg (y i)]
    rwa [branchProb_zero S s hs y d hy hd]
  · let σ := Real.sqrt (varianceCoeff S.card s*H)
    have variance_pos := mul_pos hc hH
    have hσ : 0 < σ := Real.sqrt_pos.2 variance_pos
    have he : σ^2 = varianceCoeff S.card s*H := Real.sq_sqrt variance_pos.le
    obtain ⟨lo,hi⟩ := scale σ hσ he
    let v := fun i => y i / σ
    have zero : ∑ i ∈ S, v i = 0 := by simp [v,←sum_div,centered]
    have norm : varianceCoeff S.card s * powerSum v S 2 = 1 := by
      simp only [powerSum,v,div_pow,←sum_div]
      change varianceCoeff S.card s*(H/σ^2) = 1
      rw [←mul_div_assoc,←he,div_self (pow_ne_zero _ hσ.ne')]
    rw [←branch_scale S y s d hσ]
    apply branch_of_quartic S v s g (by omega) hs zero norm hc.le hh hj hg
    · exact fun i h => score _ ((div_le_iff₀ hσ).mpr (hi i h))
    · intro z
      refine (minorant z).trans ?_
      split_ifs with hw ht ht <;> try norm_num
      have := (le_div_iff₀ hσ).mpr lo
      linarith

/-- Omit a minimum of the actual finite population. The zero-energy case wins
with probability one, so the two scalar standardization bounds are required
only at a strictly positive residual standard deviation. -/
theorem omission {n k : ℕ} (P : TwoMark.Population α n k) (g : Fin 7 → ℝ)
    {w U : ℝ} (hD : 0 ≤ P.D) (hg : g 6 ≤ 0)
    (hj : 4*jCoeff (n-1) k ≤ 1)
    (minorant : ∀ z, eval g z ≤ (if 0 ≤ w+z then 1 else 0))
    (score : ∀ z ≤ U, (k:ℝ)/((n:ℝ)-k) ≤ quartic (n-1) k g z)
    (scale : ∀ σ : ℝ, 0 < σ → σ^2 = varianceCoeff (n-1) k * energy n k (-P.D) →
      w*σ ≤ mean n k (-P.D) false ∧ P.M + (-P.D)/((n-1:ℕ):ℝ) ≤ U*σ) :
    (k:ℝ)/n ≤ P.F := by
  have rank := P.rank
  have four := P.four
  have npos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have km : (k:ℝ) < ((n-1:ℕ):ℝ) := by exact_mod_cast (show k < n-1 by omega)
  have km' : (k:ℝ) < n := by exact_mod_cast (show k < n by omega)
  have hkr : 2 ≤ (k:ℝ) := by exact_mod_cast rank
  have hm : (8:ℝ) ≤ ((n-1:ℕ):ℝ) := by exact_mod_cast (show 8 ≤ n-1 by omega)
  have hc : 0 < varianceCoeff (n-1) k := by
    unfold varianceCoeff
    exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
  have hh : 0 ≤ fourthCoeff (n-1) k := by
    unfold fourthCoeff
    have gap : (k:ℝ)+1 ≤ ((n-1:ℕ):ℝ) := by exact_mod_cast (show k+1 ≤ n-1 by omega)
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg (by linarith) (by linarith))
  have hshift : 0 ≤ mean n k (-P.D) false := by
    simp only [mean, Bool.false_eq_true, if_false, zero_sub, mul_neg, neg_div, neg_neg]
    positivity
  obtain ⟨f,support⟩ := minimumFrame P
  have size := f.card_eq
  have bound : (k:ℝ)/((n:ℝ)-k) ≤ branchProb f.s k f.y (mean n k (-P.D) false) := by
    refine scaled_branch f.s f.y k g (by omega) (by omega) f.centered (size ▸ hc) (size ▸ hh)
      (size ▸ hj) hg hshift ?_ minorant (size ▸ score) ?_
    · apply (div_le_one (sub_pos.mpr km')).mpr
      have h : (k:ℝ)+k ≤ n := by exact_mod_cast (show k+k ≤ n by omega)
      linarith
    · intro σ hσ he
      rw [size,f.norm_eq] at he
      obtain ⟨lo,hi⟩ := scale σ hσ he
      exact ⟨lo,fun i h => ((support i h).2).trans hi⟩
  rw [f.success_eq]
  have p0 : 0 ≤ (k:ℝ)/n := by positivity
  have q0 : 0 ≤ 1-(k:ℝ)/n := sub_nonneg.mpr ((div_le_one npos).mpr km'.le)
  have prod : (1-(k:ℝ)/n)*((k:ℝ)/((n:ℝ)-k)) = (k:ℝ)/n := by
    field_simp [npos.ne',sub_ne_zero.mpr km'.ne'] <;> ring
  linarith only [mul_le_mul_of_nonneg_left bound q0, prod,
    mul_nonneg p0 (branchProb_nonneg f.s (k-1) f.y (mean n k (-P.D) true))]

end
end MMSFormal.Edition24.Sextic
