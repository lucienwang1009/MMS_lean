import MMSFormal.Part03Sampling.DisjointSamples.Population

namespace MMSFormal.Spectral
open Finset MMS.Sampling MMS37.Population
noncomputable section

def densityOdds (n k : ℕ) : ℝ := (k:ℝ)/((n:ℝ)-k)

def exactOdds (n k : ℕ) (M : ℝ) : ℝ :=
  ((k:ℝ)-1)/(((n:ℝ)-k)*((n:ℝ)-2))*(((n:ℝ)-1)/(varianceCoeff n k * M^2)-n)

private theorem sharp_algebra (N K M : ℝ) (hK : 2 ≤ K) (hN : 4*K < N) (hM : 0<M) :
    let c := K*(N-K)/(N*(N-1))
    let v := (K-1)*(N-K)/((N-1)*(N-2))
    let H := 1/c-M^2-M^2/(N-1)
    let d := M*(N-K)/(N-1)
    v*H/d^2 = (K-1)/((N-K)*(N-2))*((N-1)/(c*M^2)-N) := by
  dsimp only
  have kn : K ≠ 0 := by linarith
  have n : N ≠ 0 := by linarith
  have nk : N-K ≠ 0 := by linarith
  have n1 : N-1 ≠ 0 := by linarith
  have n2 : N-2 ≠ 0 := by linarith
  field_simp [hM.ne',kn,n,nk,n1,n2] <;> ring

private theorem loose_algebra (N K M : ℝ) (hK : 2 ≤ K) (hN : 4*K < N) (hM : 0<M) :
    let c := K*(N-K)/(N*(N-1))
    let q := K/(N-K)
    c*M^2 ≤ 1 →
      (K-1)/((N-K)*(N-2))*((N-1)/(c*M^2)-N) ≤ (1+q)^2/M^2-q := by
  dsimp only
  let c := K*(N-K)/(N*(N-1))
  let e := c*M^2
  intro h
  change e≤1 at h
  have K0 : 0<K := by linarith
  have N0 : 0<N := by linarith
  have Nk : 0<N-K := by linarith
  have N1 : 0<N-1 := by linarith
  have N2 : 0<N-2 := by linarith
  have c0 : 0<c := div_pos (mul_pos K0 Nk) (mul_pos N0 N1)
  have e0 : 0<e := mul_pos c0 (sq_pos_of_pos hM)
  have hz : 0 ≤ 1/e-1 := sub_nonneg.mpr ((le_div_iff₀ e0).mpr (by linarith only [h]))
  let t := (K-1)/((N-K)*(N-2))
  have t0 : 0≤t := div_nonneg (by linarith) (mul_nonneg Nk.le N2.le)
  have t1 : t*(N-1) ≤ K/(N-K) := by
    change (K-1)/((N-K)*(N-2))*(N-1) ≤ _
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (mul_pos Nk N2) Nk]
    have hnk : (K-1)*(N-1) ≤ K*(N-2) := by nlinarith only [Nk,N1,hK,hN]
    nlinarith only [mul_le_mul_of_nonneg_right hnk Nk.le]
  change t*((N-1)/e-N) ≤ _
  calc
    _ = (t*(N-1))*(1/e-1)-t := by ring
    _ ≤ (K/(N-K))*(1/e-1) := by linarith only [t0,mul_le_mul_of_nonneg_right t1 hz]
    _ ≤ _ := by
      have h1 : (K/(N-K))*(1/e) = N*(N-1)/(N-K)^2/M^2 := by
        dsimp [e,c]
        field_simp [K0.ne',N0.ne',Nk.ne',N1.ne',hM.ne'] <;> ring
      have h2 : (1+K/(N-K))^2 = N^2/(N-K)^2 := by field_simp <;> ring
      rw [mul_sub,h1,h2,mul_one]
      gcongr
      nlinarith only [N0]

variable {α : Type*} [DecidableEq α] {n k : ℕ}

/-- The Cantelli bound on the odds of losing despite including the marked
positive coordinate. Both the sharp and the strip-wide estimates use the
same real finite-population variance. -/
theorem first_loss_odds (P : TwoMark.Population α n k) {i : α} (hi : i ∈ P.s)
    (hM : 0<P.x i) :
    let a := mean (firstLoss P i)
    a < 1 ∧ a/(1-a) ≤ exactOdds n k (P.x i) ∧
      exactOdds n k (P.x i) ≤ (1+densityOdds n k)^2/(P.x i)^2 - densityOdds n k := by
  dsimp only
  let U := residual P i
  let M := P.x i
  let a := mean (firstLoss P i)
  let y := center U P.x
  let c := varianceCoeff n k
  let d := M*((n:ℝ)-k)/((n:ℝ)-1)
  let H := powerSum y U 2
  let v := varianceCoeff U.card (k-1)
  let w := v*H
  have hn := P.four
  have hk := P.rank
  have hc : U.card=n-1 := residual_card P hi
  have K : (2:ℝ) ≤ k := by exact_mod_cast hk
  have N : 4*(k:ℝ)<n := by exact_mod_cast hn
  have Nv : ((U.card:ℕ):ℝ) = (n:ℝ)-1 := by rw [hc,Nat.cast_sub (by omega),Nat.cast_one]
  have Kr : ((k-1:ℕ):ℝ) = (k:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have Nk : 0<(n:ℝ)-k := by linarith
  have N1 : 0<(n:ℝ)-1 := by linarith
  have c0 : 0<c := by
    unfold c varianceCoeff
    exact div_pos (mul_pos (by linarith) Nk) (mul_pos (by linarith) N1)
  have d0 : 0<d := div_pos (mul_pos hM Nk) N1
  have sumU : (∑ j ∈ U,P.x j) = -M := by
    have hz := P.centered
    rw [←insert_erase hi,sum_insert (notMem_erase i P.s)] at hz
    dsimp [U,residual,M]
    linarith only [hz]
  have pop : powerSum P.x P.s 2 = 1/c := by
    have unit := P.unitVariance
    rw [P.size] at unit
    apply (eq_div_iff c0.ne').mpr
    simpa [c,powerSum,mul_comm] using unit
  have rawH : H = 1/c-M^2-M^2/((n:ℝ)-1) := by
    have restore : insert i U=P.s := insert_erase hi
    have ht : i∉U := notMem_erase i P.s
    rw [←restore] at pop
    rw [powerSum,sum_insert ht] at pop
    dsimp only [H,y]
    rw [center_sq _ _ (by omega),sumU,neg_sq,Nv,powerSum]
    dsimp only [M] at *
    linarith only [pop]
  have H0 : 0≤H := sum_nonneg fun _ _ => sq_nonneg _
  have e1 : c*M^2 ≤ 1 := by
    have hy : 0 ≤ M^2/((n:ℝ)-1) := div_nonneg (sq_nonneg _) N1.le
    have hx : M^2≤1/c := by linarith only [rawH,H0,hy]
    simpa [mul_comm] using (le_div_iff₀ c0).mp hx
  have vv : v = ((k:ℝ)-1)*((n:ℝ)-k)/(((n:ℝ)-1)*((n:ℝ)-2)) := by
    unfold v varianceCoeff
    rw [Nv,Kr]
    ring
  have w0 : 0≤w := by
    apply mul_nonneg _ H0
    rw [vv]
    exact div_nonneg (mul_nonneg (by linarith) Nk.le) (mul_nonneg N1.le (by linarith))
  have odds : w/d^2 = exactOdds n k M := by
    dsimp only [w,d]; rw [vv,rawH]
    exact sharp_algebra n k M K N hM
  have ca := MMS37.Branch.cantelli_lower U (k-1) (by omega) (fun X => ∑ j ∈ X,y j) d0 w0
    (first_moment _ _ _ (by omega) (by omega) (center_sum _ _ (by omega)))
    (second_moment _ _ _ (by omega) (by omega) (center_sum _ _ (by omega)))
  have shifted : M + ((k-1:ℕ):ℝ)*(∑ j ∈ U,P.x j)/U.card = d := by
    rw [sumU,Nv,Kr]; dsimp only [d]; field_simp <;> ring
  have ca' : d^2/(d^2+w) ≤ 1-a := by
    dsimp only [a,firstLoss]
    rw [mean_lossEvent _ _ _ _ (show k-1 ≤ U.card by omega),sub_sub_cancel,branchProb_recenter]
    change _ ≤ branchProb U _ y (M+_)
    rw [shifted]
    exact ca
  have pos : 0<d^2+w := add_pos_of_pos_of_nonneg (sq_pos_of_pos d0) w0
  have al : a<1 := by
    have := div_pos (sq_pos_of_pos d0) pos
    linarith only [this,ca']
  refine ⟨al,?_,loose_algebra n k M K N hM e1⟩
  rw [←odds]
  apply (div_le_div_iff₀ (sub_pos.mpr al) (sq_pos_of_pos d0)).mpr
  nlinarith only [(div_le_iff₀ pos).mp ca']

end
end MMSFormal.Spectral
