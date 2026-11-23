import MMSFormal.PartB_AveragedMoments.FixedSizes.SexticFixed
import MMSFormal.Part04LargeEntries.PositiveEntry.DisjointComparison

namespace MMSFormal.Edition24.Sextic.Fixed
open Finset MMS.Sampling MMS37.Population Spectral
open private score score_eq from MMSFormal.PartB_AveragedMoments.FixedSizes.SexticFixed

private def w : ℚ := 117/200
private def U : ℚ := 21/20
private def g := Hermite.sextic w 1 3
private def c (m s : ℚ) := s*(m-s)/(m*(m-1))
private def j (m s : ℚ) := (s-2)*(m-s-2)/((m-4)*(m-5))

private theorem inclusion_test {k : ℕ} (hk : k=8 ∨ k=9 ∨ k=10) :
    let m := 4*k
    let s := k-1
    let V := c m s / c (4*k+1) k
    let R := c m s * (1 + 1/(m:ℚ))
    let a := 1-(s:ℚ)/m
    let t := 1+1/(m:ℚ)
    let l := (7:ℚ)/10
    let u := (9:ℚ)/10
    g.getD 6 0 ≤ 0 ∧ 4*j m s ≤ 1 ∧ Hermite.test w 1 3 = true ∧
    (score m s (19/50) g).below U = true ∧
    0 ≤ a ∧ 0 ≤ R ∧ w^2*(V-R*l^2) ≤ (a*l)^2 ∧ (t*u)^2 ≤ U^2*(V-R*u^2) := by
  rcases hk with rfl|rfl|rfl <;> decide +kernel

/-- At each of the three boundary sizes, a maximum in [.70,.90] gives a
conditional loss probability at most .62 in the actual marked sample. -/
theorem included_loss {α : Type*} [DecidableEq α] {k : ℕ} (P : TwoMark.Population α (4*k+1) k)
    (hk : k=8 ∨ k=9 ∨ k=10) {i : α} (hi : i ∈ P.s) (mark : P.x i = P.M)
    (lo : 7/10 ≤ P.M) (hiM : P.M ≤ 9/10) : Spectral.mean (firstLoss P i) ≤ 31/50 := by
  let m := 4*k
  let s := k-1
  let S := Spectral.residual P i
  let y := center S P.x
  have rank := P.rank
  have ncard := residual_card P hi
  have sz : S.card = m := by dsimp [S,m]; omega
  have s0 : 3 ≤ s := by dsimp [s]; omega
  have h8 : 8 ≤ S.card := by dsimp [m] at sz; omega
  have hs : s ≤ S.card := by dsimp [s,m] at *; omega
  have mr : 0 < (m:ℝ) := by exact_mod_cast (show 0<m by omega)
  let a := 1-(s:ℝ)/m
  let t := 1+1/(m:ℝ)
  let V := varianceCoeff m s / varianceCoeff (4*k+1) k
  let R := varianceCoeff m s*(1+1/(m:ℝ))
  obtain ⟨lead,jok,minorant,pass,qa,qR,low,high⟩ := inclusion_test hk
  have hg : Hermite.coeffs g 6 ≤ 0 := by change (((g.getD 6 0):ℚ):ℝ) ≤ 0; exact_mod_cast lead
  have qq : 4*jCoeff m s ≤ 1 := by unfold j at jok; unfold jCoeff; exact_mod_cast jok
  have r0 : 0 ≤ R := by rcases hk with rfl|rfl|rfl <;> norm_num [R,varianceCoeff,m,s]
  have a0 : 0 ≤ a := by rcases hk with rfl|rfl|rfl <;> norm_num [a,m,s]
  have window₁ : (w:ℝ)^2*(V-R*(7/10)^2) ≤ (a*(7/10))^2 := by
    rcases hk with rfl|rfl|rfl <;> norm_num [V,R,a,varianceCoeff,m,s,w]
  have window₂ : (t*(9/10))^2 ≤ (U:ℝ)^2*(V-R*(9/10)^2) := by
    rcases hk with rfl|rfl|rfl <;> norm_num [V,R,t,varianceCoeff,m,s,U]
  have hc : 0 < varianceCoeff m s := by
    rcases hk with rfl|rfl|rfl <;> norm_num [m,s,varianceCoeff]
  have hh : 0 ≤ fourthCoeff m s := by
    rcases hk with rfl|rfl|rfl <;> norm_num [m,s,fourthCoeff]
  have sumS : ∑ h ∈ S, P.x h = -P.M := by
    have z := P.centered
    rw [←insert_erase hi,sum_insert (notMem_erase _ _),mark] at z
    change ∑ h ∈ P.s.erase i, P.x h = -P.M
    linarith only [z]
  have H : powerSum y S 2 = 1/varianceCoeff (4*k+1) k-P.M^2-P.M^2/m := by
    have unit := P.unitVariance
    rw [P.size] at unit
    have nz : varianceCoeff (4*k+1) k ≠ 0 := fun he => by simp [he] at unit
    have pow : powerSum P.x P.s 2 = 1/varianceCoeff (4*k+1) k :=
      (eq_div_iff nz).2 (by simpa [powerSum,mul_comm] using unit)
    rw [←insert_erase hi,powerSum,sum_insert (notMem_erase _ _),mark] at pow
    dsimp only [y]
    rw [center_sq S P.x (by omega),sumS,sz,neg_sq]
    change _ - _ = _
    dsimp [S,Spectral.residual,powerSum]
    linarith only [pow]
  have shift : P.x i + (s:ℝ)*(∑ j ∈ S, P.x j)/S.card = a*P.M := by
    rw [mark,sumS,sz]; dsimp [a]; ring
  have B : 19/50 ≤ branchProb S s y (a*P.M) := by
    apply scaled_branch S y s (Hermite.coeffs g) h8 hs (center_sum S P.x (by omega))
      (sz ▸ hc) (sz ▸ hh) (sz ▸ qq) hg (mul_nonneg a0 (by linarith)) (by norm_num)
      (Hermite.minorant minorant)
    · intro z hz
      have h := Q4.below_valid pass hz
      rw [score_eq] at h
      rw [sz]
      push_cast at h
      linarith only [h]
    · intro σ hσ norm
      rw [sz,H] at norm
      have var : σ^2 = V-R*P.M^2 := by rw [norm]; dsimp [V,R]; ring
      have mono₁ : (7/10:ℝ)^2 ≤ P.M^2 := sq_le_sq' (by linarith) lo
      have mono₂ : P.M^2 ≤ (9/10:ℝ)^2 := sq_le_sq' (by linarith) hiM
      have wr : 0 ≤ (w:ℝ) := by norm_num [w]
      have ur : 0 ≤ (U:ℝ) := by norm_num [U]
      have tr : 0 ≤ t := by dsimp [t]; positivity
      have sq₁ : ((w:ℝ)*σ)^2 ≤ (a*P.M)^2 := by
        nlinarith only [congrArg ((w:ℝ)^2*·) var,window₁,mul_le_mul_of_nonneg_left mono₁ (mul_nonneg (sq_nonneg (w:ℝ)) r0),
          mul_le_mul_of_nonneg_left mono₁ (sq_nonneg a)]
      have sq₂ : (t*P.M)^2 ≤ ((U:ℝ)*σ)^2 := by
        nlinarith only [congrArg ((U:ℝ)^2*·) var,window₂,mul_le_mul_of_nonneg_left mono₂ (mul_nonneg (sq_nonneg (U:ℝ)) r0),
          mul_le_mul_of_nonneg_left mono₂ (sq_nonneg t)]
      refine ⟨(abs_le_of_sq_le_sq' sq₁ (mul_nonneg a0 (by linarith))).2,?_⟩
      intro h hh'
      apply le_trans _ (abs_le_of_sq_le_sq' sq₂ (mul_nonneg ur hσ.le)).2
      have raw := P.s.le_sup' P.x (mem_of_mem_erase (show h ∈ P.s.erase i from hh'))
      change P.x h ≤ P.M at raw
      dsimp only [y,center]
      rw [sumS,sz]
      dsimp [t]; ring_nf; linarith only [raw]
  change Spectral.mean (lossEvent S s P.x (P.x i)) ≤ _
  rw [mean_lossEvent _ _ _ _ hs,branchProb_recenter,shift]
  linarith only [B]

end MMSFormal.Edition24.Sextic.Fixed
