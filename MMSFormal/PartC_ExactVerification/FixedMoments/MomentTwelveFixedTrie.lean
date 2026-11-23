import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedNormalized

namespace MMSFormal.MomentTwelve.Fixed
open Archive Bernstein
open private translate append_value translated_value from MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedNormalized

private inductive Bins (β : Type) where
  | empty
  | node (es : Weighted β) (low high : Bins β)

private def Bins.add {β} (code : ℕ) (e : β × ℚ) : ℕ → Bins β → Bins β
  | 0,.empty => .node [e] .empty .empty
  | 0,.node a l h => .node (e::a) l h
  | n+1,.empty => if code.testBit n then .node [] .empty (Bins.add code e n .empty)
                      else .node [] (Bins.add code e n .empty) .empty
  | n+1,.node a l h => if code.testBit n then .node a l (Bins.add code e n h)
                         else .node a (Bins.add code e n l) h

private def Bins.flatten {β} [DecidableEq β] : Bins β → Weighted β
  | .empty => []
  | .node a l h => l.flatten ++ combine a ++ h.flatten

private theorem node_val {β} [DecidableEq β] (Y : β → ℝ) (a : Weighted β) (l h : Bins β) :
    weightedValue (Bins.node a l h).flatten Y = (weightedValue l.flatten Y + weightedValue a Y) + weightedValue h.flatten Y := by
  change weightedValue (_ ++ _ ++ _) Y = _
  rw [append_value,append_value,combine_value]

private theorem nil_val {β} [DecidableEq β] (Y : β → ℝ) :
    weightedValue (Bins.empty (β:=β)).flatten Y = 0 := rfl

private theorem zero_val {β} (Y : β → ℝ) : weightedValue ([] : Weighted β) Y = 0 := rfl

private theorem cons_val {β} (Y : β → ℝ) (e : β × ℚ) (es : Weighted β) :
    weightedValue (e::es) Y = (e.2:ℝ)*Y e.1 + weightedValue es Y := rfl

private theorem add_val {β} [DecidableEq β] (Y : β → ℝ) (code : ℕ) (e : β × ℚ) (n : ℕ) (t : Bins β) :
    weightedValue ((Bins.add code e n t).flatten) Y = (e.2:ℝ)*Y e.1 + weightedValue t.flatten Y := by
  induction n generalizing t with
  | zero =>
    cases t <;> simp only [Bins.add,node_val,nil_val,cons_val,zero_val] <;> ring
  | succ n ih =>
    cases t <;> cases h : code.testBit n <;>
      simp only [Bins.add,h,if_true,if_false,node_val,ih,nil_val,zero_val,Bool.false_eq_true] <;> ring

private def treed {β} [DecidableEq β] (depth : ℕ) (key : β → ℕ) (es : Weighted β) : Weighted β :=
  (es.foldl (fun t e => Bins.add (key e.1) e depth t) .empty).flatten

private theorem treed_val {β} [DecidableEq β] (depth : ℕ) (key : β → ℕ) (es : Weighted β) (Y : β → ℝ) :
    weightedValue (treed depth key es) Y = weightedValue es Y := by
  have H (xs : Weighted β) (t : Bins β) :
      weightedValue ((xs.foldl (fun t e => Bins.add (key e.1) e depth t) t).flatten) Y =
        weightedValue xs Y + weightedValue t.flatten Y := by
    induction xs generalizing t with
    | nil => simp [weightedValue]
    | cons x xs ih =>
      rw [List.foldl_cons,ih,add_val]
      rw [cons_val]
      ring
  rw [treed,H]
  simp [Bins.flatten,weightedValue]

private def listCode (xs : List ℕ) : ℕ := xs.foldl (fun a b => 11*a+b) 0
private def pkCode (k : TermKey) := 61*listCode k.2 + k.1

def fastTerms (r : FixedRow) : Weighted TermKey :=
  treed 8 pkCode (((0,[]),-(r.target*(r.scale:ℚ))) ::
    (terms r).map fun a => ((a.head,a.draws),a.coeff))

def fastHead (r : FixedRow) (i : Fin 13) : Weighted (List ℕ) :=
  treed 6 listCode ((fastTerms r).map (fun e =>
    (e.1.2,e.2 * powerControl 12 (headLo r) (headHi r) i e.1.1)))

private theorem head_eq (r : FixedRow) (i : Fin 13) (Y : List ℕ → ℝ) :
    weightedValue (fastHead r i) Y = weightedValue (headRow r i) Y := by
  have lift (es : Weighted TermKey) :
      weightedValue (es.map (fun e => (e.1.2,e.2*powerControl 12 (headLo r) (headHi r) i e.1.1))) Y =
        weightedValue es (fun k => (powerControl 12 (headLo r) (headHi r) i k.1:ℝ)*Y k.2) := by
    simp only [weightedValue,List.map_map,Function.comp_def,Rat.cast_mul,mul_assoc]
  simp only [fastHead,headRow,treed_val,combine_value,lift,fastTerms,packedTerms]

def fastUnit (r : FixedRow) (i : Fin 13) : Weighted (List ℕ) :=
  treed 14 listCode (translate r.lo r.hi (fastHead r i) ++ unitKeys.map (fun g => (g,0)))

theorem fast_unit_value (r : FixedRow) (i : Fin 13) (t : Fin 4 → ℝ) :
    weightedValue (fastUnit r i) (sym t) = weightedValue (unitRow r i) (sym t) := by
  rw [fastUnit,treed_val,append_value,translated_value,head_eq,unitRow_value]
  simp [weightedValue,List.map_map,Function.comp_def]

end MMSFormal.MomentTwelve.Fixed
