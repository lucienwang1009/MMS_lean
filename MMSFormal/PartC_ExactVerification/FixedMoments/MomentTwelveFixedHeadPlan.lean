import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedTemplate

namespace MMSFormal.MomentTwelve.Fixed
open Archive Bernstein
open OneMark.Continuous (scaledWeight)
open private scaledWeight_cast from MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkFast
open private treed listCode treed_val head_eq from MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedTrie
open private directCols saved saved_eq buildTemplate partRow baseDen column_value BinomialPart.integer from MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedTemplate

private def rationalDen : List ℚ → ℕ
  | [] => 1
  | x::xs => x.den.lcm (rationalDen xs)

private theorem ratPos (xs : List ℚ) : 0 < rationalDen xs := by
  induction xs with | nil => decide | cons x xs ih => exact Nat.lcm_pos x.den_pos ih

private theorem ratDvd {xs : List ℚ} {x : ℚ} (hx : x∈xs) : x.den ∣ rationalDen xs := by
  induction xs with
  | nil => simp at hx
  | cons a xs ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact Nat.dvd_lcm_left _ _
    · exact dvd_trans (ih h) (Nat.dvd_lcm_right _ _)

private def powersOfHead (r : FixedRow) (i : Fin 13) : List ℚ :=
  (List.range 13).map (powerControl 12 (headLo r) (headHi r) i)

private def powersAsInt (r : FixedRow) (i : Fin 13) : List ℤ :=
  let fs := powersOfHead r i
  let den := rationalDen fs
  fs.map (fun q => scaledWeight q den)

private theorem head_power (r : FixedRow) (i : Fin 13) (d : ℕ) (hd : d≤12) :
    ((powersAsInt r i).getD d 0 : ℝ) = rationalDen (powersOfHead r i) *
      (powerControl 12 (headLo r) (headHi r) i d:ℝ) := by
  let fs := powersOfHead r i
  have get' : (powersAsInt r i).getD d 0 =
      scaledWeight (powerControl 12 (headLo r) (headHi r) i d) (rationalDen fs) := by
    simp [powersAsInt,fs,powersOfHead,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,show d<13 by omega]
  rw [get']
  exact scaledWeight_cast _ _ (ratDvd (List.mem_map.mpr ⟨d,List.mem_range.mpr (by omega),rfl⟩))

structure HeadPlan where
  ready : Bool
  rows : List (List (ℕ × ℤ))
  deriving DecidableEq, Lean.ToExpr

private def rawGroups (ts : Weighted TermKey) (ks : List (List ℕ)) :=
  ks.map fun k => ts.filter (fun e => e.1.2 == k)

private def encodeHead (d : ℕ) (e : TermKey × ℚ) : ℕ × ℤ := (e.1.1,scaledWeight e.2 d)

def makeHeadPlan (r : FixedRow) : HeadPlan :=
  let ts := fastTerms r
  let d := rationalDen (ts.map Prod.snd)
  let gs := rawGroups ts sourceKeys
  ⟨decide (gs.flatten.Perm ts) && ts.all (fun e => decide (e.1.1 ≤ 12)),gs.map (List.map (encodeHead d))⟩

private def foldPowers (C : List ℤ) (es : List (ℕ × ℤ)) : ℤ := (es.map fun (d,w) => w*C.getD d 0).sum

private def projectedHead (r : FixedRow) (i : Fin 13) (P : HeadPlan) : List ℤ :=
  P.rows.map (foldPowers (powersAsInt r i))

private theorem named_head (C : List ℤ) (D : ℕ) (Y : List ℕ → ℝ) (k : List ℕ) (es : Weighted TermKey)
    (named : ∀ e∈es, e.1.2=k) :
    (foldPowers C (es.map (encodeHead D)):ℝ) * Y k =
      (es.map (fun e => ((scaledWeight e.2 D:ℝ)*(C.getD e.1.1 0:ℤ))*Y e.1.2)).sum := by
  induction es with
  | nil => simp [foldPowers]
  | cons a es ih =>
    have hp := named a (.head _)
    change ((scaledWeight a.2 D*C.getD a.1.1 0 + foldPowers C (es.map (encodeHead D)):ℤ):ℝ) * Y k = _
    rw [Int.cast_add,Int.cast_mul,add_mul,ih (fun e he => named e (.tail _ he))]
    simp only [List.map_cons,List.sum_cons,hp]

private theorem named_groups (C : List ℤ) (D : ℕ) (Y : List ℕ → ℝ) (ks : List (List ℕ))
    (ts : Weighted TermKey) :
    integerValue Y ks (((rawGroups ts ks).map (List.map (encodeHead D))).map (foldPowers C)) =
      ((rawGroups ts ks).flatten.map (fun e => ((scaledWeight e.2 D:ℝ)*(C.getD e.1.1 0:ℤ))*Y e.1.2)).sum := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    change _ + integerValue Y ks (((rawGroups ts ks).map (List.map (encodeHead D))).map (foldPowers C)) = _
    rw [ih]
    simp only [rawGroups,List.map_cons,List.flatten_cons,List.map_append,List.sum_append]
    congr 1
    apply named_head
    intro a ha
    exact beq_iff_eq.mp (List.mem_filter.mp ha).2

private theorem plan_value (r : FixedRow) (i : Fin 13) (ready : (makeHeadPlan r).ready=true) (Y : List ℕ → ℝ) :
    integerValue Y sourceKeys (projectedHead r i (makeHeadPlan r)) =
      (rationalDen ((fastTerms r).map Prod.snd):ℝ) * (rationalDen (powersOfHead r i):ℝ) *
        weightedValue (fastHead r i) Y := by
  let D := rationalDen ((fastTerms r).map Prod.snd)
  let B := rationalDen (powersOfHead r i)
  change (decide ((rawGroups (fastTerms r) sourceKeys).flatten.Perm (fastTerms r)) && (fastTerms r).all (fun e => decide (e.1.1 ≤ 12))) = true at ready
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ready
  change integerValue Y sourceKeys (((rawGroups (fastTerms r) sourceKeys).map _).map _) = _
  rw [named_groups,(ready.1.map _).sum_eq,fastHead,treed_val]
  simp only [weightedValue,List.map_map,Function.comp_def,←List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro e he
  have ds := ratDvd (List.mem_map.mpr ⟨e,he,rfl⟩ : e.2 ∈ (fastTerms r).map Prod.snd)
  have dh := of_decide_eq_true (List.all_eq_true.mp ready.2 e he)
  simp only [scaledWeight_cast _ _ ds,head_power r i e.1.1 dh,Rat.cast_mul]
  ring

private theorem draw_project_nonneg (r : FixedRow) (ws : List ℤ)
    (ok : unitSign (projected unitKeys.length (directCols r) ws) = true)
    (z : Fin 4 → ℝ) (hz : ∀ j, (r.lo:ℝ) ≤ z j ∧ z j ≤ r.hi) :
    0 ≤ integerValue (sym z) sourceKeys ws := by
  choose t ht hzt using fun j => mix_interval (hz j)
  have h := unitSign_sound _ ok t ht
  let cols g := (partRow g).map (fun xs => (xs.map (BinomialPart.integer r)).sum)
  have lens (g : List ℕ) (_hg : g∈sourceKeys) : (cols g).length = unitKeys.length := by simp [cols,partRow]
  have htz : (fun j => (r.lo:ℝ)+((r.hi:ℝ)-r.lo)*t j) = z := by funext j; simpa [mul_comm] using hzt j
  have vf (g : List ℕ) (hg : g∈sourceKeys) : integerValue (sym t) unitKeys (cols g) = (baseDen r:ℝ)^10 * sym z g := by
    simpa only [cols,htz] using column_value r g hg t
  have cp : directCols r = sourceKeys.map cols := by
    simp only [directCols,saved_eq,buildTemplate,List.map_map,Function.comp_def,cols]
  rw [cp,projected_value _ _ _ _ cols _ _ lens vf] at h
  have dn : 0 < (baseDen r:ℝ) := by exact_mod_cast Nat.lcm_pos r.lo.den_pos (r.hi-r.lo).den_pos
  exact nonneg_of_mul_nonneg_right h (pow_pos dn _)

noncomputable def headPlanPass (r : FixedRow) (P : HeadPlan) : Bool :=
  let cols := directCols r
  P.ready && (List.finRange 13).all fun i =>
    unitSign (projected unitKeys.length cols (projectedHead r i P))

attribute [local irreducible] sourceKeys unitKeys saved
set_option maxHeartbeats 1000000

theorem headPlan_score (r : FixedRow) (hr : r∈fixedRows) (P : HeadPlan) (eq : P=makeHeadPlan r)
    (ok : headPlanPass r P = true) : ScoreBound r := by
  subst P
  have pars := parameters r hr
  apply head_nonneg_score r (bounded r pars.2.2.2.1 pars.2.2.2.2)
  obtain ⟨ready,ok⟩ := Bool.and_eq_true_iff.mp ok
  intro i z hz
  have h := draw_project_nonneg r _ (List.all_eq_true.mp ok i (List.mem_finRange i)) z hz
  rw [plan_value r i ready,head_eq] at h
  have d1 : (0:ℝ) < rationalDen ((fastTerms r).map Prod.snd) := by exact_mod_cast ratPos _
  have d2 : (0:ℝ) < rationalDen (powersOfHead r i) := by exact_mod_cast ratPos _
  exact nonneg_of_mul_nonneg_right h (mul_pos d1 d2)

end MMSFormal.MomentTwelve.Fixed
