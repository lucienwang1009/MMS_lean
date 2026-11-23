import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! Uniform finite sampling, centered moments and one-sided probability inequalities. -/

namespace MMS
open Finset

variable {α : Type*} [DecidableEq α]

/-- Each member is a set of indices, so equal observations are counted with multiplicity. -/
noncomputable def good (s : Finset α) (k : ℕ) (x : α → ℝ) : Finset (Finset α) :=
  (s.powersetCard k).filter fun I => 0 ≤ ∑ i ∈ I, x i

/-- Uniform probability that a sample of indexed observations has nonnegative sum. -/
noncomputable def Sampling.success (s : Finset α) (k : ℕ) (x : α → ℝ) : ℝ :=
  (good s k x).card / (s.card.choose k : ℝ)

omit [DecidableEq α] in
@[simp] theorem mem_good {s I : Finset α} {k : ℕ} {x : α → ℝ} :
    I ∈ good s k x ↔ (I ⊆ s ∧ I.card = k) ∧ 0 ≤ ∑ i ∈ I, x i := by
  simp [good, mem_powersetCard]

end MMS

namespace MMS.Sampling
open Finset

variable {ι : Type*} [DecidableEq ι]

/-- Average of a statistic over the uniformly chosen subsets of size `j`. -/
noncomputable def average (s : Finset ι) (j : ℕ) (f : Finset ι → ℝ) : ℝ :=
  (∑ t ∈ s.powersetCard j, f t) / s.card.choose j

/-- Population power sum. -/
noncomputable def powerSum (x : ι → ℝ) (s : Finset ι) (a : ℕ) : ℝ := ∑ i ∈ s, x i ^ a

/-- Sum of monomials on ordered tuples with pairwise distinct indices. -/
private noncomputable def ordered (x : ι → ℝ) : List ℕ → Finset ι → ℝ
  | [], _ => 1
  | a :: as, s => ∑ i ∈ s, x i ^ a * ordered x as (s.erase i)

private theorem sum_containing (s : Finset ι) {i : ι} (hi : i ∈ s) (j : ℕ)
    (f : Finset ι → ℝ) :
    (∑ t ∈ (s.powersetCard (j+1)).filter (i ∈ ·), f (t.erase i)) =
    ∑ u ∈ (s.erase i).powersetCard j, f u := by
  classical
  refine sum_bij' (fun t _ => t.erase i) (fun u _ => insert i u) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨ht, hi'⟩ := mem_filter.mp ht
    obtain ⟨hts, hc⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨erase_subset_erase _ hts, by simp [card_erase_of_mem hi', hc]⟩
  · intro u hu
    obtain ⟨hus, hc⟩ := mem_powersetCard.mp hu
    have hn : i ∉ u := fun h => notMem_erase i s (hus h)
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨insert_subset hi
      (hus.trans (erase_subset ..)), by simp [hn, hc]⟩, mem_insert_self ..⟩
  · intro t ht
    exact insert_erase (mem_filter.mp ht).2
  · intro u hu
    have hn : i ∉ u := fun h => notMem_erase i s ((mem_powersetCard.mp hu).1 h)
    simp [hn]
  · intros; rfl

/-- Each ordered tuple has exactly as many extensions as a fixed set
of its length. The complementary form of the binomial handles short samples. -/
private theorem sum_ordered (x : ι → ℝ) (as : List ℕ) (s : Finset ι) (j : ℕ)
    (hr : as.length ≤ s.card) (hj : j ≤ s.card) :
    (∑ t ∈ s.powersetCard j, ordered x as t) =
    ((s.card - as.length).choose (s.card-j) : ℝ) * ordered x as s := by
  classical
  induction as generalizing s j with
  | nil => simp [ordered, card_powersetCard, Nat.choose_symm hj]
  | cons a as ih =>
    cases j with
    | zero =>
      have h : s.card - (as.length+1) < s.card := by simp only [List.length_cons] at hr; omega
      simp [ordered, Nat.choose_eq_zero_of_lt h]
    | succ j =>
      change (∑ t ∈ s.powersetCard (j+1), ∑ i ∈ t, x i ^ a * ordered x as (t.erase i)) = _
      rw [sum_comm' (t' := s) (s' := fun i => (s.powersetCard (j+1)).filter (i ∈ ·)) (by
        intro t i
        simp only [mem_filter]
        exact ⟨fun h => ⟨h, (mem_powersetCard.mp h.1).1 h.2⟩, fun h => h.1⟩)]
      simp only [ordered, mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [← mul_sum, sum_containing s hi, ih]
      · have hcard := card_erase_of_mem hi
        have h₁ : (s.erase i).card - as.length = s.card - (a :: as).length := by
          simp only [List.length_cons] at *; omega
        have h₂ : (s.erase i).card - j = s.card - (j+1) := by omega
        rw [h₁, h₂]; ring
      · simp only [card_erase_of_mem hi, List.length_cons] at *; omega
      · rw [card_erase_of_mem hi]; omega

private noncomputable def inclusion (n j d : ℕ) : ℝ := (j.choose d : ℝ) / n.choose d

private theorem average_ordered (x : ι → ℝ) (as : List ℕ) (s : Finset ι) (j : ℕ)
    (hr : as.length ≤ s.card) (hj : j ≤ s.card) :
    average s j (ordered x as) = inclusion s.card j as.length * ordered x as s := by
  rw [average, sum_ordered x as s j hr hj, inclusion]
  by_cases h : as.length ≤ j
  · have hsym : (s.card - as.length).choose (s.card - j) =
        (s.card - as.length).choose (j - as.length) :=
      Nat.choose_symm_of_eq_add (by omega)
    have hmul : (s.card.choose j : ℝ) * j.choose as.length =
        s.card.choose as.length * (s.card - as.length).choose (j - as.length) := by
      exact_mod_cast Nat.choose_mul hj h
    rw [hsym]; field_simp [Nat.ne_of_gt (Nat.choose_pos hr), Nat.ne_of_gt (Nat.choose_pos hj)]
    linear_combination -(ordered x as s) * hmul
  · rw [Nat.choose_eq_zero_of_lt (by omega : s.card - as.length < s.card - j),
        Nat.choose_eq_zero_of_lt (by omega : j < as.length)]
    simp

private theorem erase_powerSum (x : ι → ℝ) (s : Finset ι) {i : ι} (hi : i ∈ s) (a : ℕ) :
    powerSum x (s.erase i) a = powerSum x s a - x i ^ a := by
  unfold powerSum
  linarith [sum_erase_add s (fun i => x i ^ a) hi]

private theorem single (x : ι → ℝ) (s : Finset ι) (a : ℕ) :
    ordered x [a] s = powerSum x s a := by simp [ordered, powerSum]

private theorem pair (x : ι → ℝ) (s : Finset ι) (a b : ℕ) :
    ordered x [a,b] s = powerSum x s a * powerSum x s b - powerSum x s (a+b) := by
  change (∑ i ∈ s, x i ^ a * ordered x [b] (s.erase i)) = _
  calc
    _ = ∑ i ∈ s, (x i ^ a * powerSum x s b - x i ^ (a+b)) := by
      apply sum_congr rfl; intro i hi; rw [single, erase_powerSum _ _ hi, pow_add]; ring
    _ = _ := by rw [sum_sub_distrib, ← sum_mul]; rfl

private theorem triple (x : ι → ℝ) (s : Finset ι) (a : ℕ) :
    ordered x [a,1,1] s =
    powerSum x s a * (powerSum x s 1 ^ 2 - powerSum x s 2)
      - powerSum x s (a+1) * (2 * powerSum x s 1) + powerSum x s (a+2) * 2 := by
  change (∑ i ∈ s, x i ^ a * ordered x [1,1] (s.erase i)) = _
  calc
    _ = ∑ i ∈ s, (x i ^ a * (powerSum x s 1 ^ 2 - powerSum x s 2)
          - x i ^ (a+1) * (2 * powerSum x s 1) + x i ^ (a+2) * 2) := by
      apply sum_congr rfl; intro i hi
      rw [pair]; simp only [erase_powerSum _ _ hi, pow_add, pow_one]; norm_num; ring
    _ = _ := by simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, powerSum]

private theorem quadruple (x : ι → ℝ) (s : Finset ι) :
    ordered x [1,1,1,1] s =
    powerSum x s 1 * (powerSum x s 1 ^ 3 - 3 * powerSum x s 1 * powerSum x s 2 +
      2 * powerSum x s 3) + powerSum x s 2 * (3 * powerSum x s 2 - 3 * powerSum x s 1 ^ 2)
      + powerSum x s 3 * (6 * powerSum x s 1) - powerSum x s 4 * 6 := by
  change (∑ i ∈ s, x i ^ 1 * ordered x [1,1,1] (s.erase i)) = _
  calc
    _ = ∑ i ∈ s, (x i ^ 1 * (powerSum x s 1 ^ 3 - 3 * powerSum x s 1 * powerSum x s 2 +
          2 * powerSum x s 3) + x i ^ 2 * (3 * powerSum x s 2 - 3 * powerSum x s 1 ^ 2)
          + x i ^ 3 * (6 * powerSum x s 1) - x i ^ 4 * 6) := by
      apply sum_congr rfl; intro i hi
      rw [triple]; simp only [erase_powerSum _ _ hi, pow_one]; norm_num; ring
    _ = _ := by simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, powerSum]

private theorem expand_two (x : ι → ℝ) (s : Finset ι) :
    powerSum x s 1 ^ 2 = ordered x [2] s + ordered x [1,1] s := by
  rw [single, pair]; norm_num; ring

private theorem expand_four (x : ι → ℝ) (s : Finset ι) :
    powerSum x s 1 ^ 4 = ordered x [4] s + 4 * ordered x [3,1] s +
      3 * ordered x [2,2] s + 6 * ordered x [2,1,1] s + ordered x [1,1,1,1] s := by
  rw [single, pair, pair, triple, quadruple]; norm_num; ring

omit [DecidableEq ι] in
theorem average_add (s : Finset ι) (j : ℕ) (f g : Finset ι → ℝ) :
    average s j (fun t => f t + g t) = average s j f + average s j g := by
  simp [average, sum_add_distrib, add_div]

omit [DecidableEq ι] in
theorem average_mul (s : Finset ι) (j : ℕ) (c : ℝ) (f : Finset ι → ℝ) :
    average s j (fun t => c * f t) = c * average s j f := by
  simp [average, ← mul_sum, mul_div_assoc]

/-- Coefficient of the population sum of squares in the sampling variance. -/
noncomputable def varianceCoeff (n j : ℕ) : ℝ := j * ((n:ℝ)-j) / (n * ((n:ℝ)-1))

/-- Finite-population correction used in the sampling fourth moment. -/
noncomputable def fourthCoeff (n j : ℕ) : ℝ :=
  ((j:ℝ)-1) * ((n:ℝ)-j-1) / (((n:ℝ)-2) * ((n:ℝ)-3))

private theorem inclusion_two (n j : ℕ) (hn : 2 ≤ n) :
    inclusion n j 1 - inclusion n j 2 = varianceCoeff n j := by
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  simp only [inclusion, varianceCoeff, Nat.choose_one_right, Nat.cast_choose_two]
  field_simp [show (n:ℝ) ≠ 0 by linarith, show (n:ℝ)-1 ≠ 0 by linarith]; ring

private theorem inclusion_four (n j : ℕ) (hn : 4 ≤ n) :
    inclusion n j 2 - 2 * inclusion n j 3 + inclusion n j 4 =
      varianceCoeff n j * fourthCoeff n j := by
  have hn' : 4 ≤ (n : ℝ) := by exact_mod_cast hn
  simp only [inclusion, Nat.cast_choose_eq_descPochhammer_div]
  norm_num [descPochhammer_succ_eval, Nat.factorial, varianceCoeff, fourthCoeff]
  field_simp [show (n:ℝ) ≠ 0 by linarith, show (n:ℝ)-1 ≠ 0 by linarith,
    show (n:ℝ)-2 ≠ 0 by linarith, show (n:ℝ)-3 ≠ 0 by linarith]; ring

/-- The first moment of the sampled sum of a centered population is zero. -/
theorem first_moment (x : ι → ℝ) (s : Finset ι) (j : ℕ) (hn : 1 ≤ s.card)
    (hj : j ≤ s.card) (hzero : ∑ i ∈ s, x i = 0) :
    average s j (fun t => ∑ i ∈ t, x i) = 0 := by
  have h := average_ordered x [1] s j hn hj
  change average s j (fun t => ordered x [1] t) = _ at h
  simpa [single, powerSum, hzero] using h

/-- Second moment of the uniform fixed-size sample from centered data. -/
theorem second_moment (x : ι → ℝ) (s : Finset ι) (j : ℕ) (hn : 2 ≤ s.card)
    (hj : j ≤ s.card) (hzero : ∑ i ∈ s, x i = 0) :
    average s j (fun t => (∑ i ∈ t, x i)^2) = varianceCoeff s.card j * powerSum x s 2 := by
  have hz : powerSum x s 1 = 0 := by simpa [powerSum] using hzero
  have h₂ := average_ordered x [2] s j (by simp only [List.length_cons, List.length_nil]; omega) hj
  have h₁₁ := average_ordered x [1,1] s j hn hj
  simp only [List.length_cons, List.length_nil] at h₂ h₁₁
  calc
    _ = average s j (fun t => ordered x [2] t + ordered x [1,1] t) := by
      simp_rw [← expand_two, powerSum, pow_one]
    _ = _ := by
      rw [average_add, h₂, h₁₁, single, pair, hz, ← inclusion_two _ _ hn]; ring

/-- Fourth moment of the uniform fixed-size sample from centered data. -/
theorem fourth_moment (x : ι → ℝ) (s : Finset ι) (j : ℕ) (hn : 4 ≤ s.card)
    (hj : j ≤ s.card) (hzero : ∑ i ∈ s, x i = 0) :
    average s j (fun t => (∑ i ∈ t, x i)^4) =
      varianceCoeff s.card j * (1-6*fourthCoeff s.card j) * powerSum x s 4 +
      3 * varianceCoeff s.card j * fourthCoeff s.card j * (powerSum x s 2)^2 := by
  have hz : powerSum x s 1 = 0 := by simpa [powerSum] using hzero
  have h4 := average_ordered x [4] s j (by simp only [List.length_cons, List.length_nil]; omega) hj
  have h31 := average_ordered x [3,1] s j (by simp only [List.length_cons, List.length_nil]; omega) hj
  have h22 := average_ordered x [2,2] s j (by simp only [List.length_cons, List.length_nil]; omega) hj
  have h211 := average_ordered x [2,1,1] s j (by simp only [List.length_cons, List.length_nil]; omega) hj
  have h1111 := average_ordered x [1,1,1,1] s j hn hj
  simp only [List.length_cons, List.length_nil] at h4 h31 h22 h211 h1111
  calc
    _ = average s j (fun t => ordered x [4] t + 4 * ordered x [3,1] t +
        3 * ordered x [2,2] t + 6 * ordered x [2,1,1] t + ordered x [1,1,1,1] t) := by
      simp_rw [← expand_four, powerSum, pow_one]
    _ = _ := by
      simp only [average_add, average_mul, h4, h31, h22, h211, h1111]
      rw [single, pair, pair, triple, quadruple, hz]
      norm_num
      linear_combination (powerSum x s 4) * inclusion_two s.card j (by omega) +
        (3 * (powerSum x s 2)^2 - 6 * powerSum x s 4) * inclusion_four s.card j hn

end MMS.Sampling

namespace MMS.Sampling

open Finset

variable {ι : Type*} [DecidableEq ι]
omit [DecidableEq ι] in
theorem average_const (s : Finset ι) (j : ℕ) (hj : j ≤ s.card) (d : ℝ) :
    average s j (fun _ => d) = d := by
  simp [average, card_powersetCard, Nat.ne_of_gt (Nat.choose_pos hj)]

end MMS.Sampling

namespace MMS

open scoped BigOperators

private theorem momentInterpolation {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    (∑ i ∈ s, x i^2)^3 ≤ (∑ i ∈ s, x i)^2 * ∑ i ∈ s, x i^4 := by
  let m (j : ℕ) := ∑ i ∈ s, x i^j
  have hm (j : ℕ) : 0 ≤ m j := Finset.sum_nonneg fun i hi => pow_nonneg (hx i hi) j
  have h12 : (m 2)^2 ≤ (m 1)*(m 3) :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul s
      (fun i hi => pow_nonneg (hx i hi) 1) (fun i hi => pow_nonneg (hx i hi) 3)
      (fun _ _ => by ring)
  have h23 : (m 3)^2 ≤ (m 2)*(m 4) :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul s
      (fun i hi => pow_nonneg (hx i hi) 2) (fun i hi => pow_nonneg (hx i hi) 4)
      (fun _ _ => by ring)
  have main : (m 2)^3 ≤ (m 1)^2*(m 4) := by
    rcases (hm 2).eq_or_lt with hz | hpos
    · rw [← hz]
      simpa using mul_nonneg (sq_nonneg (m 1)) (hm 4)
    apply le_of_mul_le_mul_right (a := m 2) _ hpos
    have h12sq := (sq_le_sq₀ (sq_nonneg _) (mul_nonneg (hm 1) (hm 3))).2 h12
    nlinarith only [h12sq, mul_le_mul_of_nonneg_left h23 (sq_nonneg (m 1))]
  simpa only [m, pow_one] using main

/-- Finite form of the strict-positive fourth-moment bound used in
section 3. For a uniform distribution the factors of the sample space
cardinality cancel on both sides, so this statement also covers empty
or constant samples. -/
theorem finiteVeraar_sharp {ι : Type*} (s : Finset ι) (y : ι → ℝ)
    (hcenter : ∑ i ∈ s, y i = 0) :
    (2 * Real.sqrt 3 - 3) * (∑ i ∈ s, y i^2)^2 ≤
      (∑ i ∈ s, if 0 < y i then (1 : ℝ) else 0) * ∑ i ∈ s, y i^4 := by
  classical
  let pos (i : ι) := if 0 < y i then y i else 0
  let neg (i : ι) := if 0 < y i then 0 else -y i
  let ind (i : ι) := if 0 < y i then (1 : ℝ) else 0
  let P := ∑ i ∈ s, pos i^2
  let N := ∑ i ∈ s, neg i^2
  let t := ∑ i ∈ s, pos i
  let K := ∑ i ∈ s, ind i
  let F := ∑ i ∈ s, y i^4
  have hp (i : ι) : 0 ≤ pos i := by dsimp [pos]; split_ifs <;> linarith
  have hn (i : ι) : 0 ≤ neg i := by dsimp [neg]; split_ifs <;> linarith
  have hpn : 0 ≤ P := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnn : 0 ≤ N := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => by dsimp [ind]; split_ifs <;> norm_num
  have hF : 0 ≤ F := Finset.sum_nonneg fun _ _ => by positivity
  have hmean : ∑ i ∈ s, neg i = t := by
    have hsum : ∑ i ∈ s, y i = (∑ i ∈ s, pos i) - ∑ i ∈ s, neg i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        dsimp [pos, neg]; split_ifs <;> ring
    dsimp [t]; linarith only [hsum, hcenter]
  have hsec : ∑ i ∈ s, y i^2 = P+N := by
    dsimp [P,N]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by dsimp [pos,neg]; split_ifs <;> ring
  have hfour : F = (∑ i ∈ s, pos i^4) + ∑ i ∈ s, neg i^4 := by
    dsimp [F]; rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by dsimp [pos,neg]; split_ifs <;> ring
  have ht2 : t^2 ≤ K*P :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul s
      (fun i _ => by dsimp [ind]; split_ifs <;> norm_num)
      (fun i _ => sq_nonneg (pos i))
      (fun i _ => by dsimp [ind,pos]; split_ifs <;> ring)
  have hp3 : P^3 ≤ t^2 * ∑ i ∈ s, pos i^4 := momentInterpolation s pos (fun i _ => hp i)
  have hn3 : N^3 ≤ t^2 * ∑ i ∈ s, neg i^4 := by
    rw [← hmean]
    exact momentInterpolation s neg (fun i _ => hn i)
  have h3 : P^3+N^3 ≤ K*P*F := by
    calc
      P^3+N^3 ≤ t^2*F := by rw [hfour, mul_add]; exact add_le_add hp3 hn3
      _ ≤ _ := mul_le_mul_of_nonneg_right ht2 hF
  rw [hsec]
  change (2 * Real.sqrt 3 - 3)*(P+N)^2 ≤ K*F
  rcases hpn.eq_or_lt with hz | hpos
  · have hNz : N = 0 := by
      by_contra! hne
      have := pow_pos (lt_of_le_of_ne hnn (Ne.symm hne)) 3
      rw [← hz] at h3
      nlinarith only [this, h3]
    rw [← hz, hNz]
    simpa using mul_nonneg hK hF
  apply le_of_mul_le_mul_right (a := P) _ hpos
  have hsqrt : (Real.sqrt 3) ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have hfactor : P^3 + N^3 - (2*Real.sqrt 3-3)*(P+N)^2*P =
      (P+N)*(Real.sqrt 3*P-(P+N))^2 := by
    linear_combination -(P+N)*P^2*hsqrt
  calc
    _ ≤ P^3+N^3 := by
      linarith only [hfactor,mul_nonneg (add_nonneg hpn hnn) (sq_nonneg (Real.sqrt 3*P-(P+N)))]
    _ ≤ _ := by simpa [mul_right_comm] using h3

end MMS

namespace MMS

open scoped BigOperators

/-- Cantelli's inequality for a uniform sample. The numerator on the left
counts the observations at or below the threshold. -/
theorem finiteCantelli {ι : Type*} (s : Finset ι) (y : ι → ℝ) {w d : ℝ}
    (hs : 0 < (s.card : ℝ)) (hd : 0 < d)
    (hcenter : ∑ i ∈ s, y i = 0)
    (hvariance : ∑ i ∈ s, y i^2 = s.card*w) :
    (∑ i ∈ s, if y i ≤ -d then (1 : ℝ) else 0) / s.card ≤ w/(w+d^2) := by
  classical
  have hw : 0 ≤ w := by
    have hsum : 0 ≤ ∑ i ∈ s, y i^2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    rw [hvariance] at hsum
    exact nonneg_of_mul_nonneg_right hsum hs
  let z := w/d
  have hz : 0 ≤ z := div_nonneg hw hd.le
  have hdz : d*z=w := by dsimp [z]; field_simp
  let B := ∑ i ∈ s, if y i ≤ -d then (1 : ℝ) else 0
  have hmarkov : B*(d+z)^2 ≤ ∑ i ∈ s, (y i-z)^2 := by
    dsimp only [B]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs with hi
    · nlinarith only [mul_nonneg (show 0 ≤ -d-y i by linarith)
          (show 0 ≤ d+2*z-y i by linarith)]
    · simpa using sq_nonneg (y i-z)
  have hexpand : ∑ i ∈ s, (y i-z)^2 = s.card*(w+z^2) := by
    calc
      _ = ∑ i ∈ s, (y i^2 - y i*(2*z) + z^2) :=
        Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
          hcenter, hvariance, nsmul_eq_mul]; ring
  rw [hexpand] at hmarkov
  have hwd : 0 < w+d^2 := by positivity
  apply (div_le_div_iff₀ hs hwd).2
  change B*(w+d^2) ≤ w*s.card
  apply le_of_mul_le_mul_right (a := w+d^2) _ hwd
  have hleft : (d+z)^2*d^2 = (w+d^2)^2 := by
    calc
      _ = (d^2+d*z)^2 := by ring
      _ = _ := by rw [hdz]; ring
  have hright : (w+z^2)*d^2 = w*(w+d^2) := by
    calc
      _ = w*d^2+(d*z)^2 := by ring
      _ = _ := by rw [hdz]; ring
  calc
    B*(w+d^2)*(w+d^2) = B*((d+z)^2*d^2) := by rw [hleft]; ring
    _ ≤ (s.card*(w+z^2))*d^2 := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hmarkov (sq_nonneg d)
    _ = _ := by rw [mul_assoc, hright]; ring

end MMS

namespace MMS.Sampling

open Finset

variable {ι : Type*} [DecidableEq ι]

omit [DecidableEq ι] in
theorem average_mono {s : Finset ι} {j : ℕ} {f g : Finset ι → ℝ}
    (h : ∀ t ∈ s.powersetCard j, f t ≤ g t) :
    average s j f ≤ average s j g :=
  div_le_div_of_nonneg_right (sum_le_sum h) (Nat.cast_nonneg _)

omit [DecidableEq ι] in
theorem average_nonneg {s : Finset ι} {j : ℕ} {f : Finset ι → ℝ}
    (h : ∀ t ∈ s.powersetCard j, 0 ≤ f t) : 0 ≤ average s j f :=
  div_nonneg (sum_nonneg h) (Nat.cast_nonneg _)

omit [DecidableEq ι] in
theorem success_eq_average (s : Finset ι) (j : ℕ) (x : ι → ℝ) :
    success s j x = average s j (fun t => if 0 ≤ ∑ i ∈ t, x i then 1 else 0) := by
  classical
  simp [success, MMS.good, average, sum_boole]

/-- Subtract the population mean. -/
noncomputable def center (s : Finset ι) (x : ι → ℝ) (i : ι) :=
  x i - (∑ l ∈ s, x l)/s.card

omit [DecidableEq ι] in
theorem center_sum (s : Finset ι) (x : ι → ℝ) (h : 0 < s.card) :
    ∑ i ∈ s, center s x i = 0 := by
  simp [center, sum_sub_distrib, nsmul_eq_mul]
  field_simp [Nat.ne_of_gt h]; ring

omit [DecidableEq ι] in
theorem center_sample (s t : Finset ι) (x : ι → ℝ) :
    ∑ i ∈ t, center s x i = ∑ i ∈ t, x i - (t.card : ℝ)*((∑ i ∈ s, x i)/s.card) := by
  simp [center, sum_sub_distrib, nsmul_eq_mul]

omit [DecidableEq ι] in
theorem center_sq (s : Finset ι) (x : ι → ℝ) (h : 0 < s.card) :
    powerSum (center s x) s 2 = powerSum x s 2 - (∑ i ∈ s, x i)^2/s.card := by
  let d := (∑ i ∈ s, x i)/(s.card : ℝ)
  calc
    _ = ∑ i ∈ s, (x i^2-x i*(2*d)+d^2) :=
      sum_congr rfl (fun _ _ => by dsimp [center,d]; ring)
    _ = _ := by
      simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, sum_const, nsmul_eq_mul, powerSum]
      dsimp [d]; field_simp [Nat.ne_of_gt h]; ring

end MMS.Sampling
