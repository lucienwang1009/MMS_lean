import MMSFormal.Part03Sampling.FiniteSampling
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! The uniform operator between two disjoint subset layers, and its action
on the incidence functions of fixed sets of labels. -/
namespace MMSFormal.Spectral

open Finset
variable {α : Type*} [DecidableEq α]

abbrev Layer (U : Finset α) (j : ℕ) := ↥(U.powersetCard j)

def incidence (A X : Finset α) : ℝ := if A ⊆ X then 1 else 0

def avoids (A X : Finset α) : ℝ := if Disjoint A X then 1 else 0

noncomputable def inclusionRate (m s j : ℕ) : ℝ := (s.choose j : ℝ) / m.choose j

/-- Uniform expectation on the k-layer, conditional on avoiding X. -/
noncomputable def disjointMean (U : Finset α) (k : ℕ) (f : Finset α → ℝ)
    (X : Finset α) : ℝ := MMS.Sampling.average (U \ X) k f

theorem count_supersets (V A : Finset α) (s : ℕ) (ha : A ⊆ V) (hj : A.card ≤ s) :
    ((V.powersetCard s).filter (A ⊆ ·)).card = (V.card-A.card).choose (s-A.card) := by
  classical
  rw [← card_sdiff_of_subset ha, ← card_powersetCard]
  refine card_bij' (fun X _ => X \ A) (fun T _ => T ∪ A) ?_ ?_ ?_ ?_
  · intro X hX
    obtain ⟨hX, hA⟩ := mem_filter.mp hX
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hX
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff hs Subset.rfl, by rw [card_sdiff_of_subset hA,hc]⟩
  · intro T hT
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hT
    obtain ⟨ht,disj⟩ := subset_sdiff.mp hs
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset ht ha,?_⟩,subset_union_right⟩
    rw [card_union_of_disjoint disj,hc]
    omega
  · intro X hX
    exact sdiff_union_of_subset (mem_filter.mp hX).2
  · intro T hT
    have hD := (subset_sdiff.mp (mem_powersetCard.mp hT).1).2
    ext i
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h => h.1.resolve_right h.2, fun h => ⟨Or.inl h,disjoint_left.mp hD h⟩⟩

theorem average_incidence (V A : Finset α) {s : ℕ} (hs : s ≤ V.card) :
    MMS.Sampling.average V s (incidence A) =
      if A ⊆ V then inclusionRate V.card s A.card else 0 := by
  classical
  rw [MMS.Sampling.average]
  have sum_eq : (∑ X ∈ V.powersetCard s, incidence A X) =
      (((V.powersetCard s).filter (A ⊆ ·)).card:ℝ) := by
    simp [incidence, sum_boole]
  rw [sum_eq]
  split_ifs with hA
  · by_cases hj : A.card ≤ s
    · rw [count_supersets V A s hA hj, inclusionRate]
      apply (div_eq_div_iff (by exact_mod_cast (Nat.choose_pos hs).ne')
        (by exact_mod_cast (Nat.choose_pos (card_le_card hA)).ne')).mpr
      exact_mod_cast (show (V.card-A.card).choose (s-A.card) * V.card.choose A.card =
        s.choose A.card * V.card.choose s by
        rw [mul_comm, ← Nat.choose_mul hs hj, mul_comm])
    · have hempty : (V.powersetCard s).filter (A ⊆ ·) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro X hX
        obtain ⟨hX,hAX⟩ := mem_filter.mp hX
        exact hj ((card_le_card hAX).trans_eq (mem_powersetCard.mp hX).2)
      simp [hempty,inclusionRate,Nat.choose_eq_zero_of_lt (lt_of_not_ge hj)]
  · have hempty : (V.powersetCard s).filter (A ⊆ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro X hX
      obtain ⟨hX,hAX⟩ := mem_filter.mp hX
      exact hA (hAX.trans (mem_powersetCard.mp hX).1)
    simp [hempty]

theorem disjointMean_incidence {U A X : Finset α} {r s : ℕ} (hA : A ⊆ U)
    (hX : X ∈ U.powersetCard r) (hrs : r+s ≤ U.card) :
    disjointMean U s (incidence A) X =
      inclusionRate (U.card-r) s A.card * avoids A X := by
  obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hX
  have hc : (U \ X).card = U.card-r := by rw [card_sdiff_of_subset hsub,hcard]
  rw [disjointMean,average_incidence _ _ (by rw [hc]; omega),hc]
  by_cases hd : Disjoint A X <;> simp [subset_sdiff,hA,hd,avoids]

/-- Inclusion-exclusion on the fixed set of labels. -/
theorem avoids_eq (A X : Finset α) :
    avoids A X = ∑ B ∈ A.powerset, (-1:ℝ)^B.card * incidence B X := by
  classical
  induction A using Finset.induction_on with
  | empty => simp [avoids,incidence]
  | @insert a A ha ih =>
    rw [sum_powerset_insert ha]
    have eq : ∀ B ∈ A.powerset, (-1:ℝ)^(insert a B).card * incidence (insert a B) X =
        (if a ∈ X then -1 else 0) * ((-1:ℝ)^B.card * incidence B X) := by
      intro B hB
      have h : a ∉ B := fun ht => ha (mem_powerset.mp hB ht)
      by_cases he : a ∈ X <;> simp [he,card_insert_of_notMem h,incidence,insert_subset_iff,pow_succ]
    rw [sum_congr rfl eq,← mul_sum,← ih]
    by_cases h : a ∈ X <;> by_cases d : Disjoint A X <;> simp [avoids,disjoint_insert_left,h,d]

end MMSFormal.Spectral
