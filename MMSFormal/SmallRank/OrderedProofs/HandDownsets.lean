import MMSFormal.SmallRank.OrderedProofs.HandCounting

namespace MMSFormal.Hand
open MMS.Small
variable {n : ℕ}

private def allowedCap (p : Fin n → Bool) (t w : List (Fin n)) := t.all p && below t w

private def direct (p : Fin n → Bool) (L w : List (Fin n)) :=
  (L.sublistsLen w.length).countP (fun t => allowedCap p t w)

private theorem direct_nilcap (p : Fin n → Bool) (L : List (Fin n)) :
    direct p L [] = 1 := by simp [direct,allowedCap,below]
private theorem direct_nillabel (p : Fin n → Bool) (v : Fin n) (w : List (Fin n)) :
    direct p [] (v::w) = 0 := by simp [direct]
private theorem direct_step (p : Fin n → Bool) (i v : Fin n) (L w : List (Fin n)) :
    direct p (i::L) (v::w) = direct p L (v::w) +
      (if p i && decide (i ≤ v) then direct p L w else 0) := by
  simp only [direct,List.length_cons,List.sublistsLen_succ_cons,List.countP_append,List.countP_map]
  cases hp : p i <;> by_cases h : i ≤ v <;>
    simp [Function.comp_def,allowedCap,below,hp,h]

private def allSuffix (p : Fin n → Bool) (L : List (Fin n)) : List (Fin n) → List ℕ
  | [] => [1]
  | i::w => direct p L (i::w) :: allSuffix p L w

private theorem allSuffix_head (p : Fin n → Bool) (L w : List (Fin n)) :
    (allSuffix p L w).headD 0 = direct p L w := by
  cases w <;> simp [allSuffix,direct_nilcap]

private def initial : List (Fin n) → List ℕ
  | [] => [1]
  | _::w => 0 :: initial w

private def advance (p : Fin n → Bool) (i : Fin n) : List (Fin n) → List ℕ → List ℕ
  | [], _ => [1]
  | v::w, a => (a.headD 0 + (if p i && decide (i ≤ v) then a.tail.headD 0 else 0)) ::
      advance p i w a.tail

private theorem advance_eq (p : Fin n → Bool) (i : Fin n) (L w : List (Fin n)) :
    advance p i w (allSuffix p L w) = allSuffix p (i::L) w := by
  induction w with
  | nil => rfl
  | cons v w ih =>
    change (direct p L (v::w) + (if p i && decide (i ≤ v) then (allSuffix p L w).headD 0 else 0)) ::
      advance p i w (allSuffix p L w) = direct p (i::L) (v::w) :: allSuffix p (i::L) w
    rw [allSuffix_head,ih,direct_step]

private theorem initial_eq (p : Fin n → Bool) (w : List (Fin n)) :
    initial w = allSuffix p [] w := by
  induction w with
  | nil => rfl
  | cons v w ih => simp [initial,allSuffix,direct_nillabel,ih]

/-- Dynamic programming over the remaining suffixes of the upper tuple.
Each label is either omitted or inserted at the first position of that suffix. -/
def countCap (p : Fin n → Bool) (w : List (Fin n)) :=
  ((List.finRange n).foldr (fun i => advance p i w) (initial w)).headD 0

private theorem countCap_eq (p : Fin n → Bool) (w : List (Fin n)) :
    countCap p w = direct p (List.finRange n) w := by
  have aux (L : List (Fin n)) : L.foldr (fun i => advance p i w) (initial w) = allSuffix p L w := by
    induction L with
    | nil => apply initial_eq
    | cons i L ih => simpa [List.foldr,ih] using advance_eq p i L w
  rw [countCap,aux,allSuffix_head]

private theorem below_meet (t u v : List (Fin n)) (h : u.length = v.length) :
    below t (List.zipWith min u v) = (below t u && below t v) := by
  induction t generalizing u v with
  | nil => cases u <;> cases v <;> simp_all [below,List.zipWith]
  | cons i t ih =>
    cases u <;> cases v <;> simp_all [below,List.zipWith,le_min_iff,Bool.and_assoc,
      Bool.and_left_comm,Bool.and_comm]

private theorem count_or {α : Type} (L : List α) (a b : α → Bool) :
    L.countP (fun t => a t || b t) + L.countP (fun t => a t && b t) =
      L.countP a + L.countP b := by
  induction L with
  | nil => simp
  | cons x L ih => cases ha : a x <;> cases hb : b x <;> simp [List.countP_cons,ha,hb] <;> omega

def countUnion (p : Fin n → Bool) (u v : List (Fin n)) :=
  countCap p u + countCap p v - countCap p (List.zipWith min u v)

private theorem countUnion_eq {k : ℕ} (p : Fin n → Bool) (u v : List (Fin n))
    (hu : u.length = k) (hv : v.length = k) :
    countUnion p u v = (selected n k [u,v] (fun t => t.all p)).length := by
  let L := (List.finRange n).sublistsLen k
  have h := count_or L (fun t => allowedCap p t u) (fun t => allowedCap p t v)
  have hu' : countCap p u = L.countP (fun t => allowedCap p t u) := by rw [countCap_eq,direct,hu]
  have hv' : countCap p v = L.countP (fun t => allowedCap p t v) := by rw [countCap_eq,direct,hv]
  have hm : countCap p (List.zipWith min u v) =
      L.countP (fun t => allowedCap p t u && allowedCap p t v) := by
    rw [countCap_eq,direct,List.length_zipWith,hu,hv,min_self]
    congr 1
    funext t
    unfold allowedCap
    rw [below_meet t u v (hu.trans hv.symm)]
    cases t.all p <;> simp
  have hlen : (selected n k [u,v] (fun t => t.all p)).length =
      L.countP (fun t => allowedCap p t u || allowedCap p t v) := by
    rw [selected,←List.countP_eq_length_filter]
    congr 1
    funext t
    simp only [List.any_cons,List.any_nil,Bool.or_false,allowedCap]
    cases t.all p <;> simp
  rw [countUnion,hu',hv',hm,hlen]
  omega

theorem double_count {k : ℕ} (u v : List (Fin n)) (hu : u.length = k) (hv : v.length = k) :
    countUnion (fun _ => true) u v = (selected n k [u,v] (fun _ => true)).length := by
  have h (t : List (Fin n)) : t.all (fun _ => true) = true := by simp
  simpa only [h] using countUnion_eq (fun _ => true) u v hu hv

theorem outside_count {k : ℕ} (C : Finset (Fin n)) (u v : List (Fin n))
    (hu : u.length = k) (hv : v.length = k) :
    countUnion (fun _ => true) u v - countUnion (fun i => decide (i ∈ C)) u v =
      (selected n k [u,v] (outside C)).length := by
  rw [double_count u v hu hv,countUnion_eq _ u v hu hv]
  simp only [selected,←List.countP_eq_length_filter]
  generalize (List.finRange n).sublistsLen k = L
  have haux : ∀ L : List (List (Fin n)),
      L.countP (fun t => true && [u,v].any (below t)) =
      L.countP (fun t => t.all (fun i => decide (i ∈ C)) && [u,v].any (below t)) +
      L.countP (fun t => outside C t && [u,v].any (below t)) := by
    intro l
    induction l with
    | nil => simp
    | cons t l ih =>
      have h : outside C t = !(t.all fun i => decide (i ∈ C)) := by
        simp [outside,List.any_eq_not_all_not]
      cases ha : t.all (fun i => decide (i ∈ C)) <;> cases hb : [u,v].any (below t) <;>
        simp only [List.countP_cons,Bool.true_and,h,ha,hb,decide_true,Bool.false_and,
          Bool.false_eq_true,Bool.not_false,Bool.not_true,ite_true,ite_false] at * <;> omega
  have h := haux L
  omega

end MMSFormal.Hand
