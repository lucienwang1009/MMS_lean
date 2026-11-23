import MMSFormal.Part02MainResults.Propagation
import MMSFormal.Part03Sampling.ConditionalMoments

/-! The random replacement at a divisibility boundary in Appendix A. -/

namespace MMSFormal.Edition24
open Finset MMS MMS.Sampling MMS37.Population
variable {α : Type*} [DecidableEq α]

private theorem count_erase_sum (s : Finset α) (j : ℕ) (f : Finset α → ℝ) :
    (∑ i ∈ s, ∑ T ∈ (s.erase i).powersetCard j, f T) =
      ((s.card-j : ℕ) : ℝ) * ∑ T ∈ s.powersetCard j, f T := by
  rw [sum_comm' (t' := s.powersetCard j) (s' := fun T => s \ T) (by
    intro i T
    simp only [mem_powersetCard, mem_sdiff]
    constructor
    · rintro ⟨hi,hT,hc⟩
      exact ⟨⟨hi,fun h => notMem_erase i s (hT h)⟩,hT.trans (erase_subset ..),hc⟩
    · rintro ⟨⟨hi,hout⟩,hT,hc⟩
      exact ⟨hi,fun a ha => mem_erase.mpr ⟨fun he => hout (he ▸ ha),hT ha⟩,hc⟩)]
  rw [mul_sum]
  apply sum_congr rfl
  intro T hT
  rw [sum_const, nsmul_eq_mul,card_sdiff_of_subset (mem_powersetCard.mp hT).1,
    (mem_powersetCard.mp hT).2]

open private sum_containing from MMSFormal.Part03Sampling.FiniteSampling in
private theorem count_insert_sum (s : Finset α) (j : ℕ) (f : Finset α → ℝ) :
    (∑ i ∈ s, ∑ T ∈ (s.erase i).powersetCard j, f (insert i T)) =
      (j+1 : ℕ) * ∑ T ∈ s.powersetCard (j+1), f T := by
  have ex (i : α) (hi : i ∈ s) :
      (∑ T ∈ (s.erase i).powersetCard j, f (insert i T)) =
      ∑ T ∈ (s.powersetCard (j+1)).filter (i ∈ ·), f T := by
    rw [← sum_containing s hi j (fun T => f (insert i T))]
    exact sum_congr rfl fun T hT => congrArg f (insert_erase (mem_filter.mp hT).2)
  rw [sum_congr rfl ex, sum_comm' (t' := s.powersetCard (j+1)) (s' := id) (by
    intro i T
    simp only [mem_filter,id_eq]
    exact ⟨fun h => h.2.symm,fun h => ⟨(mem_powersetCard.mp h.2).1 h.1,h.symm⟩⟩),mul_sum]
  apply sum_congr rfl
  intro T hT
  simp only [id_eq,sum_const,nsmul_eq_mul,(mem_powersetCard.mp hT).2]

/-- Potential losses when replacing a dummy of value d are charged only to
labels with value strictly below d. -/
theorem replacement_count (s : Finset α) (x : α → ℝ) (d : ℝ) (j : ℕ) :
    ((s.card-j : ℕ):ℝ) * branchCount s j x d ≤
      ((j+1:ℕ):ℝ)*branchCount s (j+1) x 0 +
      ((s.filter (fun i => x i < d)).card:ℝ) * (s.card-1).choose j := by
  classical
  unfold branchCount
  let W (T : Finset α) : ℝ := if 0 ≤ 0+∑ i ∈ T, x i then 1 else 0
  let V (T : Finset α) : ℝ := if 0 ≤ d+∑ i ∈ T, x i then 1 else 0
  change _ * (∑ T ∈ s.powersetCard j, V T) ≤ _ * (∑ T ∈ s.powersetCard (j+1), W T) + _
  rw [←count_erase_sum,←count_insert_sum]
  let bad (i : α) : ℝ := if x i < d then 1 else 0
  have charge : ∑ i ∈ s, ∑ _T ∈ (s.erase i).powersetCard j, bad i =
      ((s.filter (fun i => x i < d)).card:ℝ) * (s.card-1).choose j := by
    trans ∑ i ∈ s, bad i * (s.card-1).choose j
    · exact sum_congr rfl fun i hi => by
        simp [nsmul_eq_mul, card_erase_of_mem hi,mul_comm]
    rw [←sum_mul]
    simp [bad,sum_boole]
  rw [←charge,←sum_add_distrib]
  apply sum_le_sum
  intro i hi
  rw [←sum_add_distrib]
  apply sum_le_sum
  intro T hT
  have hiT : i ∉ T := fun h => notMem_erase i s ((mem_powersetCard.mp hT).1 h)
  simp only [W,V,bad, sum_insert hiT, zero_add]
  split_ifs <;> linarith


omit [DecidableEq α] in
private theorem branchCount_on (s : Finset α) (x y : α → ℝ)
    (he : ∀ i ∈ s, x i = y i) (j : ℕ) (d : ℝ) :
    branchCount s j x d = branchCount s j y d := by
  unfold branchCount
  apply sum_congr rfl
  intro T hT
  rw [sum_congr rfl fun i hi => he i ((mem_powersetCard.mp hT).1 hi)]

private theorem padded_count (s : Finset α) (x : α → ℝ) (d : ℝ) (a : α)
    (ha : a ∉ s) (q j : ℕ) (hsize : s.card+1=(q+1)*(j+1))
    (htotal : 0 ≤ d + ∑ i ∈ s, x i) :
    (s.card.choose j : ℝ) ≤ branchCount s (j+1) x 0 + branchCount s j x d := by
  classical
  let y (i : α) := if i = a then d else x i
  have hy : ∀ i ∈ s, y i = x i := by
    intro i hi
    exact if_neg (show i ≠ a from fun h => ha (h ▸ hi))
  have hc : (insert a s).card=(q+1)*(j+1) := by rwa [card_insert_of_notMem ha]
  have ht : 0 ≤ ∑ i ∈ insert a s, y i := by
    rw [sum_insert ha, sum_congr rfl hy]
    simpa [y] using htotal
  have bound := star_multiple (α := α) (Nat.zero_lt_succ j) q _ hc y ht
  rw [←hsize] at bound
  simp only [Nat.add_sub_cancel] at bound
  have count : ((good (insert a s) (j+1) y).card : ℝ) =
      branchCount (insert a s) (j+1) y 0 := by simp [branchCount,good,sum_boole]
  rw [branchCount_insert _ _ _ _ ha,branchCount_on _ _ _ hy,branchCount_on _ _ _ hy] at count
  simp [y] at count
  rw [←count]
  exact_mod_cast bound

/-- A fresh label pads the population to a multiple of the sample size. After
replacing that label, a lost winning block is charged to an entry below d. -/
theorem padding_probability (s : Finset α) (x : α → ℝ) (d : ℝ) (a : α)
    (ha : a ∉ s) (q j : ℕ) (hsize : s.card+1=(q+1)*(j+1))
    (hj : j+1 ≤ s.card) (htotal : 0 ≤ d + ∑ i ∈ s, x i) :
    (1-(s.filter (fun i => x i < d)).card/(s.card:ℝ))/((q:ℝ)+1) ≤
      branchProb s (j+1) x 0 := by
  have c := padded_count s x d a ha q j hsize htotal
  have rep := replacement_count s x d j
  have hm : 0 < s.card := by omega
  have hmr : 0 < (s.card : ℝ) := by exact_mod_cast hm
  have hc : 0 < (s.card.choose (j+1):ℝ) := by exact_mod_cast Nat.choose_pos hj
  have hq : 0 < (q:ℝ)+1 := by positivity
  have choose1 := Nat.choose_succ_right_eq s.card j
  have choose2 := star_identity hm (Nat.zero_lt_succ j)
  have e1 : (s.card.choose (j+1):ℝ)*((j:ℝ)+1) =
      s.card.choose j*((s.card:ℝ)-j) := by
    have e : (s.card.choose (j+1):ℝ)*((j+1:ℕ):ℝ)=s.card.choose j*((s.card-j:ℕ):ℝ) := by
      exact_mod_cast choose1
    simpa [Nat.cast_sub (by omega : j ≤ s.card)] using e
  have e2 : (s.card:ℝ)*(s.card-1).choose j = s.card.choose (j+1)*((j:ℝ)+1) := by
    exact_mod_cast choose2
  have es : (s.card:ℝ)+1=((q:ℝ)+1)*((j:ℝ)+1) := by exact_mod_cast hsize
  have hmul := mul_le_mul_of_nonneg_left c (sub_nonneg.mpr (show (j:ℝ) ≤ s.card by exact_mod_cast (show j ≤ s.card by omega)))
  rw [Nat.cast_sub (by omega : j ≤ s.card),Nat.cast_add_one] at rep
  let b : ℝ := (s.filter (fun i => x i < d)).card
  change _ ≤ _ + b*_ at rep
  have main : s.card.choose (j+1)*((j:ℝ)+1) ≤
      ((s.card:ℝ)+1)*branchCount s (j+1) x 0 + b*(s.card-1).choose j := by linarith only [hmul,rep,e1]
  unfold branchProb
  change (1-b/(s.card:ℝ)) / ((q:ℝ)+1) ≤ _
  rw [div_le_div_iff₀ hq hc]
  apply le_of_mul_le_mul_left (a := ((j:ℝ)+1)*(s.card:ℝ)) _ (by positivity)
  field_simp [hmr.ne']
  nlinarith only [mul_le_mul_of_nonneg_left main hmr.le,
    congrArg (fun t : ℝ => b*t) e2,congrArg (fun t : ℝ => (s.card:ℝ)*branchCount s (j+1) x 0*t) es]

/-- The two-mark induction applies to every conditional branch whose
conditional mean is nonnegative, after recentering the remaining population. -/
theorem branchProb_of_star_of_mean (s : Finset α) (x : α → ℝ) (j : ℕ) (d : ℝ)
    (H : Star α s.card j) (hj : 0 < j) (hc : j ≤ s.card)
    (hmean : 0 ≤ d+(j:ℝ)*(∑ i ∈ s, x i)/s.card) :
    (j:ℝ)/s.card ≤ branchProb s j x d := by
  have h := (star_iff_probability s (center s x) hj hc).mp
    (H s rfl _ (center_sum s x (hj.trans_le hc)).ge)
  rw [success_eq_branchProb] at h
  rw [branchProb_recenter]
  apply h.trans
  rw [branchProb_eq_average,branchProb_eq_average]
  apply average_mono
  intro T _
  split_ifs <;> linarith


omit [DecidableEq α] in
/-- Cantelli for the label charged by the replacement. When T=0 the bound is
one for positive energy, and the zero-energy population has no bad labels. -/
theorem padding_bad_fraction (s : Finset α) (x : α → ℝ)
    (hs : 0<s.card) {T : ℝ} (hsum : ∑ i ∈ s, x i=T) (hT : 0 ≤ T) :
    let H := powerSum (center s x) s 2
    (s.filter (fun i => x i < -T)).card/(s.card:ℝ) ≤
      H/(H+((s.card:ℝ)+1)^2*T^2/s.card) := by
  let m : ℝ := s.card
  let H := powerSum (center s x) s 2
  have hm : 0 < m := by dsimp [m]; exact_mod_cast hs
  have hH : 0 ≤ H := sum_nonneg fun _ _ => sq_nonneg _
  change _ / m ≤ H/(H+(m+1)^2*T^2/m)
  rcases eq_or_lt_of_le hT with ht|ht
  · rw [←ht] at hsum ⊢
    rcases eq_or_lt_of_le hH with hh|hh
    · have hzero (i : α) (hi : i∈s) : x i=0 := by
        have h : (center s x i)^2 ≤ H := single_le_sum (f := fun a => (center s x a)^2)
          (fun a _ => sq_nonneg _) hi
        simp only [center,hsum,zero_div,sub_zero] at h
        nlinarith only [h,hh,sq_nonneg (x i)]
      have hempty : (s.filter (fun i => x i < (0:ℝ)))=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        obtain ⟨hi,ha⟩ := mem_filter.mp hi
        simp [hzero i hi] at ha
      simp [hempty,←hh]
    · simpa [hh.ne'] using (div_le_iff₀ hm).mpr
        (show ((s.filter (fun i => x i < -(0:ℝ))).card:ℝ) ≤ 1*m by
          rw [one_mul]; dsimp [m]; exact_mod_cast card_filter_le _ _)
  let d := T+T/m
  have hd : 0 < d := by dsimp [d]; positivity
  have hv : ∑ i ∈ s, (center s x i)^2 = s.card*(H/m) := by
    change H=m*(H/m); field_simp
  have hc := finiteCantelli s (center s x) hm hd (center_sum s x hs) hv
  have hb : ((s.filter (fun i => x i < -T)).card:ℝ) ≤
      ∑ i∈s, if center s x i ≤ -d then (1:ℝ) else 0 := by
    rw [←sum_boole]
    apply sum_le_sum
    intro i hi
    simp only [center,hsum]
    change (if x i < -T then (1:ℝ) else 0) ≤ if x i-T/m ≤ -(T+T/m) then 1 else 0
    split_ifs <;> linarith
  apply (div_le_div_of_nonneg_right hb hm.le).trans
  apply hc.trans_eq
  change H/m/(H/m+d^2)=H/(H+(m+1)^2*T^2/m)
  have hden : 0 < H/m+d^2 := add_pos_of_nonneg_of_pos (div_nonneg hH hm.le) (sq_pos_of_pos hd)
  have hden' : 0 < H+(m+1)^2*T^2/m := add_pos_of_nonneg_of_pos hH (by positivity)
  rw [div_eq_div_iff hden.ne' hden'.ne']
  dsimp [d]
  field_simp

/-- Closed boundary inequality at m=qk-1, after bounding the actual fraction
of possible lost replacements by the residual second moment. -/
theorem padding_cantelli (s : Finset α) (x : α → ℝ) {T : ℝ}
    (hsum : ∑ i ∈ s, x i=T) (hT : 0 ≤ T) (a : α) (ha : a ∉ s)
    (q j : ℕ) (hsize : s.card+1=(q+1)*(j+1)) (hj : j+1 ≤ s.card) :
    let H := powerSum (center s x) s 2
    (1-H/(H+((s.card:ℝ)+1)^2*T^2/s.card))/((q:ℝ)+1) ≤ branchProb s (j+1) x 0 := by
  apply le_trans _ (padding_probability s x (-T) a ha q j hsize hj (by rw [hsum]; linarith))
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sub_le_sub_left (padding_bad_fraction s x (by omega) hsum hT) 1

end MMSFormal.Edition24
