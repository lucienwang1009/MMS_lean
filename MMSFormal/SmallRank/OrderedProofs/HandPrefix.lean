import MMSFormal.SmallRank.OrderedProofs.HandCounting

namespace MMSFormal.Hand
open Finset MMS.Small
open private below_sum from MMSFormal.SmallRank.RanksOneToThree

/-- The integer weight is the multiplicity of the tuple in the prefix comparison. -/
abbrev Row (n : ℕ) := List (List (Fin n) × ℕ)

def copies {n : ℕ} (r : Row n) := r.flatMap fun e => List.replicate e.2 e.1

def repeatLabels {α : Type} (d : ℕ) (s : List α) := s.flatMap (List.replicate d)

/-- Comparing both label multisets in increasing order implements the prefix test. -/
def prefixCheck {n : ℕ} (d c : ℕ) (r : Row n) : Bool :=
  below (repeatLabels d ((copies r).flatten.insertionSort (· ≤ ·))) (repeatLabels c (List.finRange n))

private theorem repeated_value {n : ℕ} (x : Fin n → ℝ) (d : ℕ) (s : List (Fin n)) :
    ((repeatLabels d s).map x).sum = d * (s.map x).sum := by
  induction s with
  | nil => simp [repeatLabels]
  | cons i s ih =>
    change ((List.replicate d i ++ repeatLabels d s).map x).sum = _
    rw [List.map_append,List.sum_append,List.map_replicate,List.sum_replicate,ih]
    simp [mul_add]

private theorem sorted_value {n : ℕ} (x : Fin n → ℝ) (s : List (Fin n)) :
    ((s.insertionSort (· ≤ ·)).map x).sum = (s.map x).sum := ((List.perm_insertionSort _ s).map x).sum_eq

private theorem find_winner {n : ℕ} (x : Fin n → ℝ) {ts : List (List (Fin n))} (hne : ts ≠ [])
    (h : 0 ≤ (ts.flatten.map x).sum) : ∃ t ∈ ts, Wins x t := by
  by_contra! hneg
  have allneg (ys : List (List (Fin n))) (hys : ys ≠ [])
      (neg : ∀ t ∈ ys, (t.map x).sum < 0) : (ys.flatten.map x).sum < 0 := by
    induction ys with
    | nil => contradiction
    | cons y ys ih =>
      cases ys with
      | nil => simpa using neg y (by simp)
      | cons z zs =>
        rw [List.flatten_cons,List.map_append,List.sum_append]
        exact add_neg (neg y (by simp)) (ih (by simp) (fun t ht => neg t (List.mem_cons_of_mem _ ht)))
  exact (not_lt_of_ge h) (allneg ts hne (fun t ht => lt_of_not_ge (hneg t ht)))

theorem hit_of_prefix {n : ℕ} (x : Fin n → ℝ) (hx : Antitone x) (ht : 0 ≤ ∑ i, x i)
    (d c : ℕ) (r : Row n) (hd : 0 < d) (hne : copies r ≠ []) (ok : prefixCheck d c r = true) :
    ∃ t ∈ r.map Prod.fst, Wins x t := by
  have hb := below_sum x hx ok
  rw [repeated_value,repeated_value,sorted_value] at hb
  have hfin : ((List.finRange n).map x).sum = ∑ i, x i := by
    rw [← List.sum_toFinset _ (List.nodup_finRange n)]
    simp
  rw [hfin] at hb
  have h := (mul_nonneg (Nat.cast_nonneg c) ht).trans hb
  obtain ⟨t,hmem,hwin⟩ := find_winner x hne ((mul_nonneg_iff_of_pos_left (by exact_mod_cast hd)).mp h)
  obtain ⟨⟨v,w⟩,hr,hv⟩ := List.mem_flatMap.mp hmem
  have eq : t = v := (List.eq_of_mem_replicate hv)
  exact ⟨t, List.mem_map.mpr ⟨(v,w),hr,eq.symm⟩, hwin⟩

end MMSFormal.Hand
