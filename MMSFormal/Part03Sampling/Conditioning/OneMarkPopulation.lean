import MMSFormal.PartA_TwoMarkedEntries.ConditionalBounds.LargeRootSlice
import MMSFormal.Part03Sampling.Conditioning.TwoMarkPopulation

/-! Conditioning a uniform sample on one marked label of a normalized population. -/
namespace MMSFormal.OneMark
open Finset MMS.Sampling MMS37.Population
noncomputable section

/-- Sum of squares after deleting a coordinate of value `z` and recentering. -/
def energy (n k : ℕ) (z : ℝ) : ℝ :=
  1 / varianceCoeff n k - z^2 - z^2 / ((n-1 : ℕ) : ℝ)

/-- The shift of the centered residual sample according to membership of the mark. -/
def mean (n k : ℕ) (z : ℝ) (included : Bool) : ℝ :=
  (if included then z else 0) -
    ((if included then k-1 else k : ℕ) : ℝ) * z / ((n-1 : ℕ) : ℝ)

/-- Both branches use the same centered population on the other labels. -/
structure ResidualFrame (α : Type*) [DecidableEq α] (n k : ℕ) (z F : ℝ) where
  s : Finset α
  y : α → ℝ
  card_eq : s.card = n-1
  centered : ∑ i ∈ s, y i = 0
  norm_eq : powerSum y s 2 = energy n k z
  success_eq : F =
    (1-(k:ℝ)/n)*branchProb s k y (mean n k z false) +
    ((k:ℝ)/n)*branchProb s (k-1) y (mean n k z true)

variable {α : Type*} [DecidableEq α] {n k : ℕ}

/-- Conditioning a centered unit-variance population, also when it is a
complement outside the original starting strip. -/
theorem normalizedFrame (S : Finset α) (size : S.card = n) (x : α → ℝ)
    (hcenter : ∑ i ∈ S, x i = 0) (unit : varianceCoeff S.card k * (∑ i ∈ S, x i^2) = 1)
    (hk : 0 < k) (hn : k < n) (a : α) (ha : a ∈ S) (lo hiBound : ℝ)
    (bounds : ∀ i ∈ S, lo ≤ x i ∧ x i ≤ hiBound) :
    ∃ f : ResidualFrame α n k (x a) (success S k x), ∀ i ∈ f.s,
      lo + x a/((n-1 : ℕ):ℝ) ≤ f.y i ∧ f.y i ≤ hiBound + x a/((n-1 : ℕ):ℝ) := by
  let s := S.erase a
  let y := center s x
  have hrestore : insert a s = S := insert_erase ha
  have ha' : a ∉ s := notMem_erase _ _
  have hc : s.card = n-1 := by simp [s,card_erase_of_mem ha,size]
  have hs : 0 < s.card := by omega
  have sumR : ∑ i ∈ s, x i = -x a := by
    have hz := hcenter
    rw [← hrestore, sum_insert ha'] at hz
    linarith
  have sumSq : powerSum x S 2 = 1 / varianceCoeff n k := by
    have hu := unit
    rw [size] at hu
    have hne : varianceCoeff n k ≠ 0 := by intro he; simp [he] at hu
    exact (eq_div_iff hne).mpr (by simpa [powerSum,mul_comm] using hu)
  have norm : powerSum y s 2 = energy n k (x a) := by
    rw [← hrestore] at sumSq
    simp only [powerSum,sum_insert ha'] at sumSq
    rw [show powerSum y s 2 = _ from center_sq s x hs, sumR,hc]
    unfold energy powerSum
    rw [neg_sq]
    linarith only [sumSq]
  have support (i : α) (hi : i ∈ s) :
      lo + x a/((n-1 : ℕ) : ℝ) ≤ y i ∧
      y i ≤ hiBound + x a/((n-1 : ℕ) : ℝ) := by
    have hi' : i ∈ S := mem_of_mem_erase hi
    obtain ⟨lower,upper⟩ := bounds i hi'
    simpa only [y,center,sumR,hc,neg_div,sub_neg_eq_add] using
      And.intro (add_le_add_right lower (x a/((n-1 : ℕ):ℝ)))
                (add_le_add_right upper (x a/((n-1 : ℕ):ℝ)))
  refine ⟨⟨s,y,hc,center_sum _ _ hs,norm,?_⟩,support⟩
  have split : success S k x =
      (1-(k:ℝ)/n)*branchProb s k x 0 + ((k:ℝ)/n)*branchProb s (k-1) x (x a) := by
    rw [← hrestore,success_eq_branchProb]
    have hc' : (s.card:ℝ)+1=n := by exact_mod_cast (show s.card+1=n by omega)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    simpa [hc'] using Certificates.LargeRoot.branchProb_insert s j (by omega) x 0 ha'
  change success S k x = _
  rw [split,branchProb_recenter s k x 0,branchProb_recenter s (k-1) x (x a),sumR,hc]
  simp only [mean,if_true,if_false,Bool.false_eq_true,zero_add,zero_sub,y,mul_neg,neg_div]
  ring_nf

/-- The two true conditional probabilities for sampling without replacement.
The distinguished label may be any member, regardless of sign or ties. -/
theorem oneMarkFrame (P : TwoMark.Population α n k) (a : α) (ha : a ∈ P.s) :
    ∃ f : ResidualFrame α n k (P.x a) P.F, ∀ i ∈ f.s,
      -P.D + P.x a/((n-1 : ℕ) : ℝ) ≤ f.y i ∧
      f.y i ≤ P.M + P.x a/((n-1 : ℕ) : ℝ) := by

  have h := normalizedFrame P.s P.size P.x P.centered P.unitVariance
    (by have := P.rank; omega) (by have := P.rank; have := P.four; omega) a ha (-P.D) P.M
  apply h
  intro i hi
  exact ⟨by simpa [TwoMark.Population.D] using P.s.inf'_le P.x hi,P.s.le_sup' P.x hi⟩

/-- Choose a minimum even when several labels attain the same value. -/
theorem minimumFrame (P : TwoMark.Population α n k) :
    ∃ f : ResidualFrame α n k (-P.D) P.F, ∀ i ∈ f.s,
      -P.D + (-P.D)/((n-1 : ℕ) : ℝ) ≤ f.y i ∧
      f.y i ≤ P.M + (-P.D)/((n-1 : ℕ) : ℝ) := by
  obtain ⟨a,ha,he⟩ := exists_mem_eq_inf' P.nonempty P.x
  have hval : P.x a = -P.D := by simpa [TwoMark.Population.D] using he.symm
  let provides (z : ℝ) := ∃ f : ResidualFrame α n k z P.F, ∀ i ∈ f.s,
    -P.D + z/((n-1 : ℕ) : ℝ) ≤ f.y i ∧ f.y i ≤ P.M + z/((n-1 : ℕ) : ℝ)
  exact (congrArg provides hval).mp (oneMarkFrame P a ha)

end
end MMSFormal.OneMark
