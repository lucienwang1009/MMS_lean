import MMSFormal.SmallRank.RanksOneToThree
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Sublists

namespace MMSFormal.Hand
open Finset MMS MMS.Small

variable {n k : ℕ}
open private below_sum from MMSFormal.SmallRank.RanksOneToThree

def Wins (x : Fin n → ℝ) (t : List (Fin n)) : Prop := 0 ≤ (t.map x).sum

def selected (n k : ℕ) (ws : List (List (Fin n))) (allowed : List (Fin n) → Bool) :=
  ((List.finRange n).sublistsLen k).filter (fun t => allowed t && ws.any (below t))

private theorem selected_sound (x : Fin n → ℝ) (hx : Antitone x)
    {ws : List (List (Fin n))} (hw : ∀ t ∈ ws, Wins x t) (allowed : List (Fin n) → Bool)
    {t : List (Fin n)} (ht : t ∈ selected n k ws allowed) :
    t.toFinset ∈ good univ k x := by
  obtain ⟨ha, hab⟩ := List.mem_filter.mp ht
  simp only [Bool.and_eq_true] at hab
  obtain ⟨b, hb, hle⟩ := List.any_eq_true.mp hab.2
  obtain ⟨hs, hk⟩ := List.mem_sublistsLen.mp ha
  have hd := (List.nodup_finRange n).sublist hs
  apply mem_good.mpr
  refine ⟨⟨subset_univ _, (List.toFinset_card_of_nodup hd).trans hk⟩, ?_⟩
  rw [List.sum_toFinset _ hd]
  exact (hw b hb).trans (below_sum x hx hle)

private theorem selected_card (ws : List (List (Fin n))) (allowed : List (Fin n) → Bool) :
    ((selected n k ws allowed).map List.toFinset).toFinset.card = (selected n k ws allowed).length := by
  rw [List.toFinset_card_of_nodup, List.length_map]
  refine List.Nodup.map_on ?_ ((List.nodup_sublistsLen k (List.nodup_finRange n)).filter _)
  intro a ha b hb h
  have sorted (s : List (Fin n)) (hs : s ∈ selected n k ws allowed) :
      s.Sorted (· < ·) := (List.pairwise_lt_finRange n).sublist
        (List.mem_sublistsLen.mp (List.mem_filter.mp hs).1).1
  exact (sorted a ha).eq_of_mem_iff (sorted b hb) (fun x => by
    simpa only [List.mem_toFinset] using (Finset.ext_iff.mp h x))

theorem count_selected (x : Fin n → ℝ) (hx : Antitone x) (ws : List (List (Fin n)))
    (hw : ∀ t ∈ ws, Wins x t) :
    (selected n k ws (fun _ => true)).length ≤ (good univ k x).card := by
  rw [← selected_card]
  apply card_le_card
  intro I hI
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hI)
  exact selected_sound x hx hw _ ht

def outside (C : Finset (Fin n)) (t : List (Fin n)) : Bool := t.any fun i => decide (i ∉ C)

theorem count_with_core (x : Fin n → ℝ) (hx : Antitone x) (ws : List (List (Fin n)))
    (hw : ∀ t ∈ ws, Wins x t) (C : Finset (Fin n)) {g : ℕ} (hg : g ≤ (good C k x).card) :
    (selected n k ws (outside C)).length + g ≤ (good univ k x).card := by
  let s := ((selected n k ws (outside C)).map List.toFinset).toFinset
  have hs : s.card = (selected n k ws (outside C)).length := selected_card _ _
  have hd : Disjoint s (good C k x) := by
    apply disjoint_left.mpr
    intro I hi hj
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
    have h := (List.mem_filter.mp ht).2
    simp only [Bool.and_eq_true] at h
    obtain ⟨i,hi,hic⟩ := List.any_eq_true.mp h.1
    exact (of_decide_eq_true hic) ((mem_good.mp hj).1.1 (List.mem_toFinset.mpr hi))
  rw [←hs]
  apply (Nat.add_le_add_left hg _).trans
  rw [← card_union_of_disjoint hd]
  apply card_le_card
  intro I hi
  rcases mem_union.mp hi with h | h
  · obtain ⟨s,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    exact selected_sound x hx hw _ ht
  · obtain ⟨⟨_,hk⟩,hw⟩ := mem_good.mp h
    exact mem_good.mpr ⟨⟨subset_univ _,hk⟩,hw⟩

end MMSFormal.Hand
