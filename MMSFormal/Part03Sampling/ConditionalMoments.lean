import MMSFormal.Part03Sampling.FiniteSampling

/-! Conditional branch probabilities and centered residual moments for arbitrary finite populations. -/
namespace MMS37.Population
open Finset MMS MMS.Sampling
variable {ι : Type*} [DecidableEq ι]

noncomputable def branchCount (s : Finset ι) (j : ℕ) (x : ι → ℝ) (d : ℝ) : ℝ :=
  ∑ t ∈ s.powersetCard j, if 0 ≤ d + ∑ i ∈ t, x i then (1 : ℝ) else 0

noncomputable def branchProb (s : Finset ι) (j : ℕ) (x : ι → ℝ) (d : ℝ) : ℝ :=
  branchCount s j x d / s.card.choose j

theorem branchCount_insert (s : Finset ι) (j : ℕ) (x : ι → ℝ) (d : ℝ)
    {a : ι} (ha : a ∉ s) :
    branchCount (insert a s) (j+1) x d =
      branchCount s (j+1) x d + branchCount s j x (d+x a) := by
  classical
  have hno : ∀ {t : Finset ι}, t ∈ s.powersetCard j → a ∉ t :=
    fun ht h => ha ((mem_powersetCard.mp ht).1 h)
  have hdis : Disjoint (s.powersetCard (j+1)) ((s.powersetCard j).image (insert a)) := by
    apply disjoint_left.mpr
    intro t ht him
    obtain ⟨u, _, rfl⟩ := mem_image.mp him
    exact ha ((mem_powersetCard.mp ht).1 (mem_insert_self ..))
  have hinj : Set.InjOn (insert a) (s.powersetCard j : Set (Finset ι)) := by
    intro t ht u hu he
    have h := congrArg (fun w : Finset ι => w.erase a) he
    simpa [hno ht,hno hu] using h
  unfold branchCount
  rw [powersetCard_succ_insert ha, sum_union hdis, sum_image hinj]
  congr 1
  apply sum_congr rfl
  intro t ht
  rw [sum_insert (hno ht),add_assoc]

omit [DecidableEq ι] in
theorem branchProb_recenter (s : Finset ι) (j : ℕ) (x : ι → ℝ) (d : ℝ) :
    branchProb s j x d =
      branchProb s j (center s x) (d+(j : ℝ)*(∑ i ∈ s, x i)/s.card) := by
  unfold branchProb branchCount
  congr 1
  apply sum_congr rfl
  intro t ht
  rw [center_sample, (mem_powersetCard.mp ht).2]
  ring_nf

omit [DecidableEq ι] in
theorem success_eq_branchProb (s : Finset ι) (j : ℕ) (x : ι → ℝ) :
    success s j x = branchProb s j x 0 := by
  rw [success_eq_average]
  simp [average,branchProb,branchCount]

open private ordered single pair triple inclusion average_ordered from MMSFormal.Part03Sampling.FiniteSampling

/-- Third moment of the sample sum on the centered slice. -/
theorem third_moment (x : ι → ℝ) (s : Finset ι) (j : ℕ) (hn : 3 ≤ s.card)
    (hj : j ≤ s.card) (hz : ∑ i ∈ s, x i = 0) :
    average s j (fun t => (∑ i ∈ t, x i)^3) =
      varianceCoeff s.card j * (((s.card : ℝ) - 2*j)/(s.card-2)) * powerSum x s 3 := by
  have h1 : powerSum x s 1 = 0 := by simpa [powerSum] using hz
  have ex (t : Finset ι) : powerSum x t 1 ^ 3 =
      ordered x [3] t + 3 * ordered x [2,1] t + ordered x [1,1,1] t := by
    rw [single,pair,triple]; norm_num; ring
  have h3 := average_ordered x [3] s j (by simp only [List.length_cons,List.length_nil]; omega) hj
  have h21 := average_ordered x [2,1] s j (by simp only [List.length_cons,List.length_nil]; omega) hj
  have h111 := average_ordered x [1,1,1] s j (by simp only [List.length_cons,List.length_nil]; omega) hj
  calc
    _ = average s j (fun t => ordered x [3] t + 3*ordered x [2,1] t + ordered x [1,1,1] t) := by
      simp_rw [← ex,powerSum,pow_one]
    _ = _ := by
      simp only [average_add,average_mul,h3,h21,h111]
      rw [single,pair,triple,h1]
      simp only [List.length_cons,List.length_nil]
      norm_num [inclusion, Nat.cast_choose_eq_descPochhammer_div,descPochhammer_succ_eval,
        Nat.factorial,varianceCoeff]
      have hr : (3 : ℝ) ≤ s.card := by exact_mod_cast hn
      field_simp [show (s.card : ℝ) ≠ 0 by linarith, show (s.card : ℝ)-1 ≠ 0 by linarith,
        show (s.card : ℝ)-2 ≠ 0 by linarith]
      ring

omit [DecidableEq ι] in
theorem branchProb_eq_average (s : Finset ι) (j : ℕ) (x : ι → ℝ) (d : ℝ) :
    branchProb s j x d = average s j (fun t => if 0 ≤ d + ∑ i ∈ t, x i then 1 else 0) := rfl

omit [DecidableEq ι] in
theorem residual_parameters (s : Finset ι) (y : ι → ℝ) (A B : ℝ)
    (hb : ∀ i ∈ s, -B ≤ y i ∧ y i ≤ A) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    let H := powerSum y s 2
    let η := powerSum y s 3 / H
    let ξ := powerSum y s 4 / H
    0 ≤ H ∧ powerSum y s 3 = H*η ∧ powerSum y s 4 = H*ξ ∧
    -B ≤ η ∧ η ≤ A ∧ η^2 ≤ ξ ∧ ξ ≤ H ∧ ξ ≤ A*B+(A-B)*η := by
  classical
  let H := powerSum y s 2
  have hn : 0 ≤ H := sum_nonneg fun i _ => sq_nonneg (y i)
  have single_le (i : ι) (hi : i ∈ s) : y i ^ 2 ≤ H :=
    single_le_sum (f := fun k => y k^2) (fun k _ => sq_nonneg _) hi
  change 0 ≤ H ∧ _
  refine ⟨hn, ?_⟩
  rcases hn.eq_or_lt with he|hp
  · have hzero (i : ι) (hi : i ∈ s) : y i = 0 := by nlinarith [single_le i hi]
    have hpow (n : ℕ) (hh : n ≠ 0) : powerSum y s n = 0 :=
      sum_eq_zero fun i hi => by rw [hzero i hi,zero_pow hh]
    simp [hpow 3 (by decide),hpow 4 (by decide),hA,hB,mul_nonneg hA hB]
    exact hn
  let η := powerSum y s 3/H
  let ξ := powerSum y s 4/H
  have hm3 : H*η = powerSum y s 3 := by dsimp [η]; field_simp
  have hm4 : H*ξ = powerSum y s 4 := by dsimp [ξ]; field_simp
  change powerSum y s 3 = H*η ∧ powerSum y s 4 = H*ξ ∧ _
  refine ⟨hm3.symm,hm4.symm,?_,?_,?_,?_,?_⟩
  · apply le_of_mul_le_mul_left (a := H) _ hp
    rw [hm3]
    change (∑ i ∈ s, y i^2) * (-B) ≤ ∑ i ∈ s, y i^3
    rw [sum_mul]
    exact sum_le_sum fun i hi => by nlinarith only [mul_nonneg (sq_nonneg (y i)) (sub_nonneg.mpr (hb i hi).1)]
  · apply le_of_mul_le_mul_left (a := H) _ hp
    rw [hm3]
    change (∑ i ∈ s, y i^3) ≤ (∑ i ∈ s, y i^2)*A
    rw [sum_mul]
    exact sum_le_sum fun i hi => by nlinarith only [mul_nonneg (sq_nonneg (y i)) (sub_nonneg.mpr (hb i hi).2)]
  · apply le_of_mul_le_mul_left (a := H) _ hp
    rw [hm4]
    have nonneg (i : ι) : 0 ≤ y i^4 - y i^3*(2*η) + y i^2*η^2 :=
      by nlinarith only [mul_nonneg (sq_nonneg (y i)) (sq_nonneg (y i-η))]
    have hv := sum_nonneg (s := s) (fun i _ => nonneg i)
    simp only [sum_add_distrib,sum_sub_distrib,← sum_mul] at hv
    change 0 ≤ powerSum y s 4 - powerSum y s 3*(2*η) + H*η^2 at hv
    rw [← hm3] at hv
    linarith
  · apply le_of_mul_le_mul_left (a := H) _ hp
    rw [hm4]
    change (∑ i ∈ s, y i^4) ≤ (∑ i ∈ s, y i^2)*H
    rw [sum_mul]
    exact sum_le_sum fun i hi => by nlinarith only [mul_nonneg (sq_nonneg (y i)) (sub_nonneg.mpr (single_le i hi))]
  · apply le_of_mul_le_mul_left (a := H) _ hp
    rw [hm4]
    have nonneg (i : ι) (hi : i ∈ s) :
        0 ≤ y i^2*(A*B) + y i^3*(A-B) - y i^4 :=
      by nlinarith only [mul_nonneg (sq_nonneg (y i)) (mul_nonneg
        (sub_nonneg.mpr (hb i hi).2) (show 0 ≤ y i+B by linarith [(hb i hi).1]))]
    have hv := sum_nonneg (s := s) nonneg
    simp only [sum_sub_distrib,sum_add_distrib,← sum_mul] at hv
    change 0 ≤ H*(A*B) + powerSum y s 3*(A-B) - powerSum y s 4 at hv
    rw [← hm3] at hv
    linarith

omit [DecidableEq ι] in
theorem branchProb_nonneg (s : Finset ι) (j : ℕ) (y : ι → ℝ) (d : ℝ) :
    0 ≤ branchProb s j y d := by
  rw [branchProb_eq_average]
  apply average_nonneg
  intro _ _
  split <;> norm_num

omit [DecidableEq ι] in
theorem branchProb_zero (s : Finset ι) (j : ℕ) (hj : j ≤ s.card) (y : ι → ℝ) (d : ℝ)
    (hy : ∀ i ∈ s, y i=0) (hd : 0 ≤ d) : branchProb s j y d=1 := by
  have h (t : Finset ι) (ht : t ∈ s.powersetCard j) : ∑ i ∈ t,y i=0 :=
    sum_eq_zero fun i hi => hy i ((mem_powersetCard.mp ht).1 hi)
  unfold branchProb branchCount
  have he : (∑ t ∈ s.powersetCard j, if 0 ≤ d + ∑ i ∈ t, y i then (1 : ℝ) else 0) =
      (s.powersetCard j).card := by
    calc
      _ = ∑ t ∈ s.powersetCard j, (1:ℝ) := sum_congr rfl fun t ht => by simp [h t ht,hd]
      _ = _ := by simp
  rw [he,card_powersetCard,div_self]
  exact_mod_cast (Nat.choose_pos hj).ne'

end MMS37.Population
