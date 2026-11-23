import MMSFormal.Part02MainResults.Propagation

/-! Ordered-subset certificates and the three smallest ranks. -/

namespace MMS.Small
open Finset
variable {n k : ℕ}

def below : List (Fin n) → List (Fin n) → Bool
  | [], [] => true
  | a :: as, b :: bs => decide (a ≤ b) && below as bs
  | _, _ => false

private theorem below_sum (x : Fin n → ℝ) (hx : Antitone x)
    {a b : List (Fin n)} (h : below a b = true) : (b.map x).sum ≤ (a.map x).sum := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [below]
  | cons i a ih =>
    cases b with
    | nil => simp [below] at h
    | cons j b =>
      simp only [below, Bool.and_eq_true, decide_eq_true_eq] at h
      simpa using add_le_add (hx h.1) (ih h.2)

def covered (n k : ℕ) (witnesses : List (List (Fin n))) : Finset (Finset (Fin n)) :=
  ((((List.finRange n).sublistsLen k).filter fun t => witnesses.any (below t)).map List.toFinset).toFinset

theorem count_of_witnesses (x : Fin n → ℝ) (hx : Antitone x) (witnesses : List (List (Fin n)))
    (hw : ∀ w ∈ witnesses, 0 ≤ (w.map x).sum)
    {a : ℕ} (hc : a ≤ (covered n k witnesses).card) : a ≤ (good univ k x).card := by
  apply hc.trans
  apply card_le_card
  intro I hI
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hI)
  obtain ⟨ht, h⟩ := List.mem_filter.mp ht
  obtain ⟨w, hw', hle⟩ := List.any_eq_true.mp h
  obtain ⟨htsub, htk⟩ := List.mem_sublistsLen.mp ht
  have hd := (List.nodup_finRange n).sublist htsub
  apply mem_good.mpr
  refine ⟨⟨subset_univ _, (List.toFinset_card_of_nodup hd).trans htk⟩, ?_⟩
  rw [List.sum_toFinset _ hd]
  exact (hw w hw').trans (below_sum x hx hle)

/-- Sort an arbitrary indexed population, then transfer its certified subsets back. -/
theorem star_of_sorted {α : Type*} [DecidableEq α]
    (H : ∀ x : Fin n → ℝ, Antitone x → 0 ≤ ∑ i, x i →
      (n-1).choose (k-1) ≤ (good univ k x).card) : Star α n k := by
  classical
  intro s hs x htotal
  let e := (s.equivFinOfCardEq hs).symm
  let f : Fin n → ℝ := fun i => x (e i)
  let τ := Tuple.sort (fun i => OrderDual.toDual (f i))
  let emb : Fin n ↪ α := (τ.trans e).toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hm : Antitone (fun i => x (emb i)) := Tuple.monotone_sort (fun i => OrderDual.toDual (f i))
  have hrange : univ.map emb = s := by
    ext a
    constructor
    · intro ha
      obtain ⟨i, _, rfl⟩ := mem_map.mp ha
      exact (e (τ i)).property
    · intro ha
      obtain ⟨i, hi⟩ := (τ.trans e).surjective ⟨a,ha⟩
      exact mem_map.mpr ⟨i, mem_univ _, congrArg Subtype.val hi⟩
  have hsum : 0 ≤ ∑ i, x (emb i) := by
    rw [← sum_map, hrange]
    exact htotal
  apply (H _ hm hsum).trans
  apply card_le_card_of_injOn (fun I => I.map emb)
  · intro I hI
    obtain ⟨⟨_, hc⟩, hp⟩ := mem_good.mp hI
    apply mem_good.mpr
    exact ⟨⟨hrange ▸ map_subset_map.mpr (subset_univ I), by simpa using hc⟩, by simpa using hp⟩
  · exact (Finset.map_injective emb).injOn

end MMS.Small

/-! ## Certificates for sample sizes two and three -/

namespace MMS.Small
open Finset

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Close a branch by counting the subsets dominated by the listed witnesses. -/
local macro "count_witnesses " hx:term:max ws:term:max : tactic =>
  `(tactic| (
    refine count_of_witnesses _ $hx $ws ?_ (by decide)
    simp_all only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, add_assoc, and_true, true_and]))

/-- Supply the adjacent inequalities of the sorted population to linear arithmetic. -/
local macro "adjacent_bounds " x:term:max hx:term:max cols:num,* : tactic => do
  let cols := cols.getElems
  let mut steps := #[]
  for (a,b) in cols.toList.zip (cols.toList.drop 1) do
    steps := steps.push (← `(tactic| have : $x $b ≤ $x $a := $hx (by decide)))
  `(tactic| ($steps:tactic*))

theorem star_7_2 {α : Type*} [DecidableEq α] : Star α 7 2 := by
  apply star_of_sorted
  intro x hx ht
  change 6 ≤ (good univ 2 x).card
  have total : 0 ≤ x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 := by
    simpa [Fin.sum_univ_succ, add_assoc] using ht
  adjacent_bounds x hx 0, 1, 2, 3, 4, 5, 6
  have pos_0_3 : 0 ≤ x 0 + x 3 := by linarith
  by_cases pos_2_5 : 0 ≤ x 2 + x 5
  · count_witnesses hx [[2,5]]
  · by_cases pos_1_4 : 0 ≤ x 1 + x 4
    · count_witnesses hx [[1,4]]
    · by_cases pos_0_5 : 0 ≤ x 0 + x 5
      · by_cases pos_1_3 : 0 ≤ x 1 + x 3
        · count_witnesses hx [[0,5],[1,3]]
        · have pos_0_6 : 0 ≤ x 0 + x 6 := by linarith
          count_witnesses hx [[0,6]]
      · have pos_2_3 : 0 ≤ x 2 + x 3 := by linarith
        count_witnesses hx [[2,3]]

theorem star_11_3 {α : Type*} [DecidableEq α] : Star α 11 3 := by
  apply star_of_sorted
  intro x hx ht
  change 45 ≤ (good univ 3 x).card
  have total : 0 ≤ x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 + x 10 := by
    simpa [Fin.sum_univ_succ, add_assoc] using ht
  adjacent_bounds x hx 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10
  have pos_0_3_7 : 0 ≤ x 0 + x 3 + x 7 := by linarith
  by_cases pos_2_6_8 : 0 ≤ x 2 + x 6 + x 8
  · count_witnesses hx [[2,6,8]]
  · by_cases pos_1_4_8 : 0 ≤ x 1 + x 4 + x 8
    · by_cases pos_1_5_9 : 0 ≤ x 1 + x 5 + x 9
      · count_witnesses hx [[1,5,9]]
      · by_cases pos_2_5_7 : 0 ≤ x 2 + x 5 + x 7
        · count_witnesses hx [[1,4,8],[2,5,7]]
        · have pos_0_3_9 : 0 ≤ x 0 + x 3 + x 9 := by linarith
          by_cases pos_0_6_9 : 0 ≤ x 0 + x 6 + x 9
          · count_witnesses hx [[1,4,8],[0,6,9]]
          · have pos_2_3_7 : 0 ≤ x 2 + x 3 + x 7 := by linarith
            by_cases pos_1_3_10 : 0 ≤ x 1 + x 3 + x 10
            · count_witnesses hx [[1,4,8],[2,3,7],[1,3,10]]
            · have pos_3_4_8 : 0 ≤ x 3 + x 4 + x 8 := by linarith
              count_witnesses hx [[0,3,9],[3,4,8]]
    · by_cases pos_2_4_6 : 0 ≤ x 2 + x 4 + x 6
      · by_cases pos_0_5_9 : 0 ≤ x 0 + x 5 + x 9
        · by_cases pos_2_5_7 : 0 ≤ x 2 + x 5 + x 7
          · count_witnesses hx [[0,5,9],[2,5,7]]
          · have pos_0_3_10 : 0 ≤ x 0 + x 3 + x 10 := by linarith
            count_witnesses hx [[2,4,6],[0,5,9],[0,3,10]]
        · have pos_2_3_7 : 0 ≤ x 2 + x 3 + x 7 := by linarith
          by_cases pos_2_5_7 : 0 ≤ x 2 + x 5 + x 7
          · by_cases pos_0_2_10 : 0 ≤ x 0 + x 2 + x 10
            · count_witnesses hx [[2,5,7],[0,2,10]]
            · have pos_5_6_7 : 0 ≤ x 5 + x 6 + x 7 := by linarith
              count_witnesses hx [[5,6,7]]
          · have pos_2_3_10 : 0 ≤ x 2 + x 3 + x 10 := by linarith
            count_witnesses hx [[2,4,6],[2,3,10]]
      · have pos_0_3_10 : 0 ≤ x 0 + x 3 + x 10 := by linarith
        by_cases pos_0_5_9 : 0 ≤ x 0 + x 5 + x 9
        · by_cases pos_1_3_7 : 0 ≤ x 1 + x 3 + x 7
          · by_cases pos_0_7_9 : 0 ≤ x 0 + x 7 + x 9
            · count_witnesses hx [[0,3,10],[1,3,7],[0,7,9]]
            · have pos_2_3_10 : 0 ≤ x 2 + x 3 + x 10 := by linarith
              count_witnesses hx [[0,5,9],[2,3,10]]
          · have pos_0_9_10 : 0 ≤ x 0 + x 9 + x 10 := by linarith
            count_witnesses hx [[0,9,10]]
        · have pos_2_3_10 : 0 ≤ x 2 + x 3 + x 10 := by linarith
          count_witnesses hx [[2,3,10]]

theorem star_13_3 {α : Type*} [DecidableEq α] : Star α 13 3 := by
  apply star_of_sorted
  intro x hx ht
  change 66 ≤ (good univ 3 x).card
  have total : 0 ≤ x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 + x 10 + x 11 + x 12 := by
    simpa [Fin.sum_univ_succ, add_assoc] using ht
  adjacent_bounds x hx 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12
  have pos_0_4_8 : 0 ≤ x 0 + x 4 + x 8 := by linarith
  by_cases pos_2_7_10 : 0 ≤ x 2 + x 7 + x 10
  · count_witnesses hx [[2,7,10]]
  · by_cases pos_2_5_9 : 0 ≤ x 2 + x 5 + x 9
    · count_witnesses hx [[2,5,9]]
    · by_cases pos_1_4_10 : 0 ≤ x 1 + x 4 + x 10
      · by_cases pos_0_7_11 : 0 ≤ x 0 + x 7 + x 11
        · count_witnesses hx [[1,4,10],[0,7,11]]
        · have pos_3_4_6 : 0 ≤ x 3 + x 4 + x 6 := by linarith
          by_cases pos_2_5_8 : 0 ≤ x 2 + x 5 + x 8
          · count_witnesses hx [[1,4,10],[3,4,6],[2,5,8]]
          · have pos_1_4_12 : 0 ≤ x 1 + x 4 + x 12 := by linarith
            count_witnesses hx [[3,4,6],[1,4,12]]
      · have pos_0_7_8 : 0 ≤ x 0 + x 7 + x 8 := by linarith
        by_cases pos_2_5_7 : 0 ≤ x 2 + x 5 + x 7
        · by_cases pos_0_5_11 : 0 ≤ x 0 + x 5 + x 11
          · count_witnesses hx [[0,7,8],[2,5,7],[0,5,11]]
          · have pos_6_7_8 : 0 ≤ x 6 + x 7 + x 8 := by linarith
            count_witnesses hx [[6,7,8]]
        · have pos_0_11_12 : 0 ≤ x 0 + x 11 + x 12 := by linarith
          count_witnesses hx [[0,11,12]]

end MMS.Small

namespace MMSFormal.Assembly
open MMS

theorem smallInitial {α : Type*} [DecidableEq α] {n k : ℕ}
    (hk : 0 < k) (hs : k ≤ 3) (hl : 4*k < n) (hr : n < 5*k) : Star α n k := by
  have cases : (n = 9 ∧ k = 2) ∨ (n = 13 ∧ k = 3) ∨ (n = 14 ∧ k = 3) := by omega
  rcases cases with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact star_add_sample (n := 7) (k := 2) (by decide) (by decide) Small.star_7_2
  · exact Small.star_13_3
  · exact star_add_sample (n := 11) (k := 3) (by decide) (by decide) Small.star_11_3

/-- Unconditional MMS for the three smallest ranks throughout the half-line. -/
theorem smallRanks {α : Type*} [DecidableEq α] {n k : ℕ}
    (hk : 0 < k) (hs : k ≤ 3) (hn : 4*k ≤ n) : Star α n k :=
  star_of_initial_interval (a := 4) (by decide) hk (fun _ => smallInitial hk hs) n hn

end MMSFormal.Assembly
