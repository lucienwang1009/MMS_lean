import MMSFormal.PartA_TwoMarkedEntries.UpperRanges.LargeNegative
import MMSFormal.PartA_TwoMarkedEntries.UpperRanges.Cells

namespace MMSFormal.Edition24.TwoUpper
open Finset MMS MMS.Sampling MMS37 MMS37.Population Second
open MMSFormal.Certificates.LargeRoot
noncomputable section
variable {α : Type*} [DecidableEq α] {n k : ℕ} {M D F : ℝ}

private theorem cantelli_at {s : Finset α} {j : ℕ} {y : α → ℝ} {w B d z : ℝ}
    (m : Moments s j y w B) (hd : 0<d) (hz : 0≤z) (std : z*w≤d^2) :
    z/(1+z) ≤ branchProb s j y d := by
  have w0 : 0≤w := m.second ▸ average_nonneg (fun _ _ => sq_nonneg _)
  apply le_trans _ (Branch.cantelli_lower s j m.draw (fun I => ∑ i ∈ I,y i)
    hd w0 m.mean m.second)
  apply (div_le_div_iff₀ (by linarith) (add_pos_of_pos_of_nonneg (sq_pos_of_pos hd) w0)).mpr
  linarith only [std]

private theorem chooseCell {p M : ℝ} (pLo : 1/5≤p) (pHi : p≤2/9)
    (mLo : 3/2≤M) (mHi : M≤8/5) : ∃ i, let r := cells i
      ((r.l:ℝ)≤p ∧ p≤r.u) ∧ ((r.mlo:ℝ)≤M ∧ M≤r.mhi) := by
  by_cases p₁ : p ≤ 205/1000
  · by_cases ml : M ≤ 31/20
    · exact ⟨0,by norm_num [cells]; exact ⟨⟨pLo,by linarith⟩,mLo,ml⟩⟩
    · exact ⟨1,by norm_num [cells]; exact ⟨⟨pLo,by linarith⟩,by linarith,mHi⟩⟩
  · by_cases p₂ : p ≤ 211/1000
    · by_cases ml : M ≤ 31/20
      · exact ⟨2,by
          change (((205/1000:ℚ):ℝ)≤p ∧ p≤((211/1000:ℚ):ℝ)) ∧ (((3/2:ℚ):ℝ)≤M ∧ M≤((31/20:ℚ):ℝ))
          norm_num; constructor <;> constructor <;> linarith⟩
      · exact ⟨3,by
          change (((205/1000:ℚ):ℝ)≤p ∧ p≤((211/1000:ℚ):ℝ)) ∧ (((31/20:ℚ):ℝ)≤M ∧ M≤((8/5:ℚ):ℝ))
          norm_num; constructor <;> constructor <;> linarith⟩
    · by_cases ml : M ≤ 31/20
      · exact ⟨4,by
          change (((211/1000:ℚ):ℝ)≤p ∧ p≤((223/1000:ℚ):ℝ)) ∧ (((3/2:ℚ):ℝ)≤M ∧ M≤((31/20:ℚ):ℝ))
          norm_num; constructor <;> constructor <;> linarith⟩
      · exact ⟨5,by
          change (((211/1000:ℚ):ℝ)≤p ∧ p≤((223/1000:ℚ):ℝ)) ∧ (((31/20:ℚ):ℝ)≤M ∧ M≤((8/5:ℚ):ℝ))
          norm_num; constructor <;> constructor <;> linarith⟩

private theorem cell_frame (i : Fin 6) (f : ResidualFrame α n k M D F)
    (hk : 4≤k) (hn : 4*k<n) (ih : Smaller α n) (dm : D≤M)
    (hp : 1/5≤(k:ℝ)/n) (hp' : (k:ℝ)/n≤2/9) (ht : 1/(n:ℝ)≤1/32)
    (pFit : ((cells i).l:ℝ)≤(k:ℝ)/n ∧ (k:ℝ)/n≤(cells i).u)
    (mFit : ((cells i).mlo:ℝ)≤M ∧ M≤(cells i).mhi)
    (dFit : 11/10≤D ∧ D≤31/20) : (k:ℝ)/n ≤ F := by
  let r := cells i
  let p : ℝ := k/n
  let t : ℝ := 1/n
  let u := branchParameters p t M D
  let B := fun j => branchProb f.s (k-Marks.count j) f.y (u j).mean
  have tp : 0≤t := by dsimp [t]; positivity
  have positive : 0<p := by change 0 < (k:ℝ)/n; linarith
  have small : p<1 := by change (k:ℝ)/n < 1; linarith
  have check (j : Fin 7) : 0≤(r.test j).poly (Rat.cast : ℚ→ℝ) p t M D := by
    apply Second.valid (cell_checked i j) pFit _ mFit _
    · show (((cells i).box).tLo:ℝ)≤t ∧ t≤((cells i).box).tHi
      norm_num [Cell.box]; exact ⟨tp,ht⟩
    · norm_num [Cell.box]; exact dFit
  have c₀ := Second.caps (p:=p) (M:=M) (D:=D) .neither r.B₀ tp ht (check 0) (check 1)
  have c₁ := Second.caps (p:=p) (M:=M) (D:=D) .maximumOnly r.B₁ tp ht (check 3) (check 4)
  have q₀ := frame_moments f hk hn .neither c₀
  have q₁ := frame_moments f hk hn .maximumOnly c₁
  have std0 := Second.standard (p:=p) (M:=M) (D:=D) .neither (by decide) (r.τ^2) true
    positive small tp ht (check 2)
  have std1 := Second.standard (p:=p) (M:=M) (D:=D) .maximumOnly (by decide) r.z false
    positive small tp ht (check 5)
  have sc := Second.score (p:=p) (M:=M) (D:=D) r.f₀ r.f₁ none tp ht (check 6)
  obtain ⟨t0,tm,z1,f0max,f1max,small0,small1⟩ := cell_constants i
  have b0 : (r.f₀:ℝ) ≤ B .neither := negative_moments q₀ t0 tm
    (by simpa only [if_true,Rat.cast_pow] using std0) small0 f0max
  have md := maxmean hp hp' tp ht (by linarith [dFit.1] : 0<M) (by linarith [dFit.1] : 0<D)
  have b1 : (r.f₁:ℝ) ≤ B .maximumOnly := by
    change (if r.squared then _ else _) at small1
    cases yes : r.squared with
    | true =>
      simp only [yes,if_true] at small1
      exact positive_moments q₁ md z1 std1 small1 f1max
    | false =>
      rw [yes] at small1
      exact small1.trans (cantelli_at q₁ md (by linarith only [z1]) std1)
  have card := f.card_eq
  have npos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have frac : (p-2*t)/(1-2*t)=((k-2:ℕ):ℝ)/f.s.card := by
    rw [card,Nat.cast_sub (by omega : 2≤k),Nat.cast_sub (by omega : 2≤n),Nat.cast_ofNat]
    dsimp [p,t]
    rw [show 1-2*(1/(n:ℝ))=((n:ℝ)-2)/n by field_simp,
      show (k:ℝ)/n-2*(1/(n:ℝ))=((k:ℝ)-2)/n by ring]
    exact div_div_div_cancel_right₀ npos.ne' _ _
  have b2 : (p-2*t)/(1-2*t) ≤ B .both := frac ▸ both_inductive_frame hk hn f ih dm
  have pos (j : Marks) : 0 ≤ (u j).mass := by
    cases j <;> apply div_nonneg _ (by linarith) <;> apply mul_nonneg <;> linarith
  rw [f.success_eq]
  change p ≤ (u .neither).mass*B .neither + (u .minimumOnly).mass*B .minimumOnly +
      (u .maximumOnly).mass*B .maximumOnly + (u .both).mass*B .both
  apply sc.trans
  change (u .neither).mass*r.f₀ + (u .maximumOnly).mass*r.f₁ + (u .both).mass*((p-2*t)/(1-2*t)) ≤ _
  linarith only [mul_le_mul_of_nonneg_left b0 (pos .neither),mul_le_mul_of_nonneg_left b1 (pos .maximumOnly),
    mul_le_mul_of_nonneg_left b2 (pos .both),
    mul_nonneg (pos .minimumOnly) (branchProb_nonneg f.s (k-Marks.minimumOnly.count) f.y (u .minimumOnly).mean)]

/-- The entire second middle/upper two-mark rectangle, including D=M. -/
theorem largeM_population (P : TwoMark.Population α n k) (hk : 8≤k)
    (low : 9*k≤2*n) (high : n≤5*k) (ih : Smaller α n)
    (mlo : 3/2≤P.M) (mhi : P.M≤8/5) (dlo : 11/10≤P.D) : (k:ℝ)/n ≤ P.F := by
  by_cases far : 31/20≤P.D
  · exact highD_population P hk low high ih (by linarith) mhi far
  obtain ⟨f,-⟩ := twoMarkFrame P (by linarith)
  have hn := P.four
  have npos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hp : 1/5≤(k:ℝ)/n := (le_div_iff₀ npos).mpr (by linarith [show (n:ℝ)≤5*k by exact_mod_cast high])
  have hp' : (k:ℝ)/n≤2/9 := (div_le_iff₀ npos).mpr (by linarith [show 9*(k:ℝ)≤2*n by exact_mod_cast low])
  have ht : 1/(n:ℝ)≤1/32 := (div_le_iff₀ npos).mpr (by linarith [show (32:ℝ)≤n by exact_mod_cast (show 32≤n by omega)])
  rcases le_total P.M P.D with le|le
  · exact above_frame f (by omega) hn hp hp' ht (ih (by omega) (by omega) (by omega))
      le (by linarith) mhi (by linarith) (by linarith)
  · obtain ⟨i,pFit,mFit⟩ := chooseCell hp hp' mlo mhi
    exact cell_frame i f (by omega) hn ih le hp hp' ht pFit mFit ⟨dlo,le_of_not_ge far⟩

end
end MMSFormal.Edition24.TwoUpper
