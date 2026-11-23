import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedPopulation

namespace MMSFormal.MomentTwelve.Fixed
open Finset Archive Bernstein

abbrev Weighted (β : Type) := List (β × ℚ)
noncomputable def weightedValue {β} (es : Weighted β) (Y : β → ℝ) : ℝ :=
  (es.map fun e => (e.2:ℝ) * Y e.1).sum

private def insertCoeff {β} [DecidableEq β] (k : β) (q : ℚ) : Weighted β → Weighted β
  | [] => [(k,q)]
  | a::as => if a.1=k then (k,q+a.2)::as else a::insertCoeff k q as

def combine {β} [DecidableEq β] (xs : Weighted β) : Weighted β :=
  xs.foldr (fun e ts => insertCoeff e.1 e.2 ts) []

private theorem insert_value {β} [DecidableEq β] (k : β) (q : ℚ) (es : Weighted β) (Y : β → ℝ) :
    weightedValue (insertCoeff k q es) Y = (q:ℝ)*Y k + weightedValue es Y := by
  induction es with
  | nil => simp [weightedValue,insertCoeff]
  | cons a as ih =>
    by_cases h : a.1=k
    · simp [h,weightedValue,insertCoeff,add_mul,add_assoc]
    · simp only [insertCoeff,h,if_false,weightedValue,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]; ring

theorem combine_value {β} [DecidableEq β] (es : Weighted β) (Y : β → ℝ) :
    weightedValue (combine es) Y = weightedValue es Y := by
  induction es with
  | nil => rfl
  | cons a as ih =>
    change weightedValue (insertCoeff a.1 a.2 (combine as)) Y = _
    rw [insert_value,ih]; rfl

abbrev TermKey := ℕ × List ℕ

def packedTerms (r : FixedRow) : Weighted TermKey :=
  combine (((0,[]),-(r.target*(r.scale:ℚ))) ::
    (terms r).map fun a => ((a.head,a.draws),a.coeff))

def headRow (r : FixedRow) (i : Fin 13) : Weighted (List ℕ) :=
  combine ((packedTerms r).map (fun e =>
    (e.1.2,e.2 * powerControl 12 (headLo r) (headHi r) i e.1.1)))

private theorem head_value (r : FixedRow) (i : Fin 13) (Y : List ℕ → ℝ) :
    weightedValue (headRow r i) Y =
      -(r.target:ℝ)*(r.scale:ℝ) * Y [] +
      ((terms r).map fun e => (e.coeff:ℝ) * (powerControl 12 (headLo r) (headHi r) i e.head:ℝ) * Y e.draws).sum := by
  let φ (k : TermKey) := (powerControl 12 (headLo r) (headHi r) i k.1:ℝ)*Y k.2
  rw [headRow,combine_value]
  have eq : weightedValue ((packedTerms r).map fun e => (e.1.2,e.2*powerControl 12 (headLo r) (headHi r) i e.1.1)) Y =
      weightedValue (packedTerms r) φ := by
    simp only [weightedValue,List.map_map,Function.comp_def,Rat.cast_mul,φ,mul_assoc]
  rw [eq,packedTerms,combine_value]
  have zero (a b : ℚ) (i : Fin 13) : powerControl 12 a b i 0 = 1 := by simp [powerControl]
  simp [weightedValue,φ,zero,mul_assoc,Function.comp_def]

private theorem empty_sym (z : Fin 4 → ℝ) : sym z [] = 1 := by
  simp [sym,symPower4,Fintype.card_perm,Nat.factorial,List.getD]

theorem head_nonneg_score (r : FixedRow) (valid : ControlsBounded (terms r))
    (h : ∀ i z, (∀ j : Fin 4, (r.lo:ℝ) ≤ z j ∧ z j ≤ (r.hi:ℝ)) → 0 ≤ weightedValue (headRow r i) (sym z)) :
    ScoreBound r := by
  intro x z hx hz
  obtain ⟨t,ht,xt⟩ := mix_interval hx
  let basis' := basis 12 t
  have pos : 0 ≤ ∑ i, basis' i * weightedValue (headRow r i) (sym z) :=
    sum_nonneg fun i _ => mul_nonneg (nonneg ht i) (h i _ hz)
  have sums (ts : List Atom) (val : ControlsBounded ts) :
      (∑ i, basis' i * (ts.map (fun e => (e.coeff:ℝ) *
        (powerControl 12 (headLo r) (headHi r) i e.head:ℝ) * sym z e.draws)).sum) =
      evalTerms ts x (sym z) := by
    induction ts with
    | nil => simp [evalTerms]
    | cons e ts ih =>
      have he := (val e List.mem_cons_self).1
      have htail := ih fun a ha => val a (List.mem_cons_of_mem e ha)
      simp only [List.map_cons,List.sum_cons,mul_add,sum_add_distrib,htail]
      change _ + _ = _ + _
      congr 1
      change _ = (e.coeff:ℝ) * x^e.head * sym z e.draws
      rw [←xt,←recover 12 (headLo r) (headHi r) t e.head he,mul_sum,sum_mul]
      exact sum_congr rfl fun i _ => by dsimp [basis']; ring
  simp_rw [head_value,empty_sym,mul_one,mul_add] at pos
  rw [sum_add_distrib,←sum_mul,sums _ valid,show ∑ i, basis' i = 1 from total _ _,one_mul] at pos
  linarith

end MMSFormal.MomentTwelve.Fixed
