import MMSFormal.SmallRank.OrderedProofs.HandDownsets
import MMSFormal.SmallRank.OrderedProofs.HandPrefix

namespace MMSFormal.Hand
open MMS Finset
variable {n k : ℕ}

structure Block (n : ℕ) where
  multiplier : ℕ
  uniformCopies : ℕ
  row : Row n

def Block.valid (b : Block n) : Bool :=
  decide (0 < b.multiplier) && !(copies b.row).isEmpty && prefixCheck b.multiplier b.uniformCopies b.row

private theorem Block.winner (b : Block n) (ok : b.valid = true)
    (x : Fin n → ℝ) (hx : Antitone x) (ht : 0 ≤ ∑ i, x i) :
    ∃ e ∈ b.row, Wins x e.1 := by
  simp only [Block.valid,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.isEmpty_eq_false_iff] at ok
  obtain ⟨w,hw,hwin⟩ := hit_of_prefix x hx ht b.multiplier b.uniformCopies b.row ok.1.1 ok.1.2 ok.2
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hw
  exact ⟨e,he,hwin⟩

/-- A leaf combines two winning downsets with a lower bound on a fixed subpopulation. -/
def leaf (k : ℕ) (C : Finset (Fin n)) (g target : ℕ) (u v : List (Fin n)) : Bool :=
  decide (u.length = k ∧ v.length = k) &&
    (let total := countUnion (fun _ => true) u v
     decide (target ≤ total) || decide (target ≤ total - countUnion (fun i => decide (i ∈ C)) u v + g))

theorem leaf_sound (x : Fin n → ℝ) (hx : Antitone x) (C : Finset (Fin n)) {g target : ℕ}
    (hg : g ≤ (good C k x).card) {u v : List (Fin n)} (hu : Wins x u) (hv : Wins x v)
    (ok : leaf k C g target u v = true) : target ≤ (good univ k x).card := by
  simp only [leaf,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  have both : ∀ t ∈ [u,v], Wins x t := by simp [hu,hv]
  rcases ok with ⟨⟨lu,lv⟩,bound | bound⟩
  · rw [double_count u v lu lv] at bound
    exact bound.trans (count_selected x hx [u,v] both)
  · rw [outside_count C u v lu lv] at bound
    exact bound.trans (count_with_core x hx [u,v] both C hg)

structure Certificate (n : ℕ) where
  root : Block n
  continuations : List (List (Fin n) × Block n)

def Certificate.check (data : Certificate n) (k : ℕ) (C : Finset (Fin n)) (g target : ℕ) : Bool :=
  data.root.valid && data.root.row.all (fun (u,_) =>
    leaf k C g target u u || data.continuations.any (fun (pivot,next) =>
      decide (pivot = u) && next.valid && next.row.all (fun (v,_) => leaf k C g target u v)))

theorem Certificate.sound (data : Certificate n) (x : Fin n → ℝ) (hx : Antitone x)
    (ht : 0 ≤ ∑ i, x i) (C : Finset (Fin n)) {g target : ℕ} (hg : g ≤ (good C k x).card)
    (ok : data.check k C g target = true) : target ≤ (good univ k x).card := by
  simp only [Certificate.check,Bool.and_eq_true] at ok
  obtain ⟨⟨u,d⟩,hr,hu⟩ := data.root.winner ok.1 x hx ht
  have root := List.all_eq_true.mp ok.2 (u,d) hr
  simp only [Bool.or_eq_true] at root
  rcases root with h | h
  · exact leaf_sound x hx C hg hu hu h
  · obtain ⟨⟨pivot,next⟩,_,hn⟩ := List.any_eq_true.mp h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hn
    obtain ⟨⟨rfl,hvalid⟩,hnext⟩ := hn
    obtain ⟨⟨v,e⟩,hm,hv⟩ := next.winner hvalid x hx ht
    exact leaf_sound x hx C hg hu hv (List.all_eq_true.mp hnext (v,e) hm)

end MMSFormal.Hand
