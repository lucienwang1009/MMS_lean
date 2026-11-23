import MMSFormal.Part03Sampling.DisjointSamples.ConditionalUpperBound
import MMSFormal.Part03Sampling.Conditioning.OneMarkPopulation
import MMSFormal.Part03Sampling.ConditionalBounds

namespace MMSFormal.Spectral
open Finset MMS.Sampling MMS37.Population
noncomputable section
variable {α : Type*} [DecidableEq α] {n k : ℕ}

def winEvent (U : Finset α) (j : ℕ) (x : α → ℝ) (d : ℝ) : Shell U j :=
  restrict U j (fun X => if 0 ≤ d+∑ i ∈ X,x i then 1 else 0)

def lossEvent (U : Finset α) (j : ℕ) (x : α → ℝ) (d : ℝ) : Shell U j :=
  constant U j 1-winEvent U j x d

theorem winEvent_bool (U : Finset α) (j : ℕ) (x : α → ℝ) (d : ℝ) (Y : Layer U j) :
    winEvent U j x d Y=0 ∨ winEvent U j x d Y=1 := by
  change (if _ then _ else _) = _ ∨ _
  by_cases h : 0 ≤ d+∑ i ∈ Y.val,x i <;> simp [winEvent,restrict,h]

theorem lossEvent_bool (U : Finset α) (j : ℕ) (x : α → ℝ) (d : ℝ) (Y : Layer U j) :
    lossEvent U j x d Y=0 ∨ lossEvent U j x d Y=1 := by
  change 1-winEvent U j x d Y=0 ∨ 1-winEvent U j x d Y=1
  rcases winEvent_bool U j x d Y with h|h <;> simp [h]

theorem mean_winEvent (U : Finset α) (j : ℕ) (x : α → ℝ) (d : ℝ) :
    mean (winEvent U j x d) = branchProb U j x d := by
  exact mean_restrict U j (fun X => if 0 ≤ d+∑ i ∈ X,x i then 1 else 0)

theorem mean_lossEvent (U : Finset α) (j : ℕ) (x : α → ℝ) (d : ℝ) (hj : j ≤ U.card) :
    mean (lossEvent U j x d) = 1-branchProb U j x d := by
  letI := layer_nonempty hj
  change mean (fun Y => 1-winEvent U j x d Y) = _
  rw [mean_sub,mean_const,mean_winEvent]

def residual (P : TwoMark.Population α n k) (i : α) := P.s.erase i

def firstLoss (P : TwoMark.Population α n k) (i : α) :=
  lossEvent (residual P i) (k-1) P.x (P.x i)

def secondWin (P : TwoMark.Population α n k) (i : α) :=
  winEvent (residual P i) k P.x 0

theorem residual_card (P : TwoMark.Population α n k) {i : α} (hi : i ∈ P.s) :
    (residual P i).card = n-1 := by rw [residual,card_erase_of_mem hi,P.size]

theorem marked_split (P : TwoMark.Population α n k) {i : α} (hi : i ∈ P.s) :
    let p := (k:ℝ)/n
    P.F = p*(1-mean (firstLoss P i))+(1-p)*mean (secondWin P i) := by
  have hk := P.rank
  have hn := P.four
  have hc := residual_card P hi
  change _ = _*(1-mean (lossEvent _ _ _ _)) + _ * mean (winEvent _ _ _ _)
  rw [mean_lossEvent _ _ _ _ (by omega),sub_sub_cancel,mean_winEvent]
  change success P.s k P.x = _
  have restore : insert i (residual P i) = P.s := insert_erase hi
  rw [←restore,success_eq_branchProb]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [MMSFormal.Certificates.LargeRoot.branchProb_insert (residual P i) j (by omega) P.x 0 (notMem_erase i P.s)]
  have hn' : ((residual P i).card:ℝ)+1=n := by exact_mod_cast (show (residual P i).card+1=n by omega)
  simp [hn',add_comm]

/-- Under a counterexample the first loss has positive probability, and the
second winning mass is at most the original marked-branch odds times it. -/
theorem counterexample_rates (P : TwoMark.Population α n k) {i : α} (hi : i ∈ P.s)
    (h : P.F < (k:ℝ)/n) :
    0 < mean (firstLoss P i) ∧ mean (secondWin P i) < ((k:ℝ)/(n-k))*mean (firstLoss P i) := by
  have hk := P.rank
  have hn := P.four
  have npos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have less : (k:ℝ)<n := by exact_mod_cast (show k<n by omega)
  have pp : 0 < (k:ℝ)/n := div_pos (by exact_mod_cast (show 0<k by omega)) npos
  have pl : (k:ℝ)/n < 1 := (div_lt_one npos).mpr less
  have bn : 0 ≤ mean (secondWin P i) := mean_nonneg fun X =>
    (winEvent_bool (residual P i) k P.x 0 X).elim (fun e => by change 0 ≤ winEvent _ _ _ _ X; simp [e])
      (fun e => by change 0 ≤ winEvent _ _ _ _ X; simp [e])
  have eq := marked_split P hi
  dsimp only at eq
  have key : (1-(k:ℝ)/n)*mean (secondWin P i) < ((k:ℝ)/n)*mean (firstLoss P i) := by
    linarith only [h,eq]
  constructor
  · exact pos_of_mul_pos_right (lt_of_le_of_lt (mul_nonneg (sub_nonneg.mpr pl.le) bn) key) pp.le
  · have hden : (0:ℝ)<n-k := sub_pos.mpr less
    have hq : ((k:ℝ)/n)/(1-(k:ℝ)/n) = (k:ℝ)/(n-k) := by field_simp <;> ring
    rw [←hq,div_mul_eq_mul_div,lt_div_iff₀ (sub_pos.mpr pl)]
    rwa [mul_comm]

/-- A lower bound for every positive-total complement applies after each
actual first loss. The conclusion is a lower bound for the conditional
probability used in the spectral comparison. -/
theorem complement_lower (P : TwoMark.Population α n k) {i : α} (hi : i ∈ P.s)
    {K : ℝ} (lb : ∀ C ⊆ P.s, C.card=n-k → 0 < ∑ a ∈ C,P.x a → K ≤ success C k P.x)
    (ha : 0 < mean (firstLoss P i)) : K ≤ joint (firstLoss P i) (secondWin P i)/mean (firstLoss P i) := by
  apply (le_div_iff₀ ha).mpr
  rw [joint,←mean_scale]
  apply mean_mono
  intro X
  let U := residual P i
  have hc := residual_card P hi
  obtain ⟨hX,hsize⟩ := mem_powersetCard.mp X.prop
  have hrank := P.rank
  have hn := P.four
  have hUs : U ⊆ P.s := erase_subset .. 
  have htotal : (∑ j ∈ U, P.x j) = -P.x i := by
    have hz := P.centered
    rw [←insert_erase hi, sum_insert (notMem_erase i P.s)] at hz
    change (∑ j ∈ P.s.erase i, P.x j) = _
    linarith only [hz]
  have hC : (U \ X.val).card = n-k := by rw [card_sdiff_of_subset hX,hsize]; omega
  have he : transfer U (k-1) k (secondWin P i) X = success (U \ X.val) k P.x := by
    change transfer U _ _ (restrict U k _) X = _
    rw [transfer_restrict,disjointMean,success_eq_average]
    simp
  by_cases lose : P.x i + ∑ j ∈ X.val, P.x j < 0
  · have hf : firstLoss P i X = 1 := by simp [firstLoss,lossEvent,constant,winEvent,restrict,not_le.mpr lose]
    have hsum := sum_sdiff hX (f:=P.x)
    change _ = ∑ j ∈ U,P.x j at hsum
    rw [htotal] at hsum
    have hCp : 0 < ∑ j ∈ U \ X.val,P.x j := by linarith only [lose,hsum]
    rw [hf,one_mul,mul_one,he]
    exact lb _ ((sdiff_subset ..).trans hUs) hC hCp
  · have hf : firstLoss P i X = 0 := by simp [firstLoss,lossEvent,constant,winEvent,restrict,le_of_not_gt lose]
    simp [hf]

end
end MMSFormal.Spectral
