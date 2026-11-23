import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedProjector

namespace MMSFormal.MomentTwelve.Fixed
open Archive Bernstein
open private treed treed_val listCode head_eq from MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedTrie
open private den_mem den_pos from MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedPacked
open private append_value from MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedNormalized

def sourceKeys : List (List ℕ) :=
  [[],[1],[2],[3],[4],[5],[1,1,1],[6],[1,1,2],[1,1,3],[7],[1,1,4],[8],[9],[2,2,2],[10],
   [1,1],[1,2],[1,3],[1,4],[1,5],[1,6],[1,2,2],[1,7],[1,2,3],[2,2],[2,3],[2,4],[2,5],
   [2,6],[3,3],[3,4],[3,5],[4,4],[1,1,1,1]]

private def coeffRow (r : FixedRow) (g : List ℕ) : Weighted (List ℕ) :=
  treed 14 listCode (translateGroup r.lo r.hi g ++ unitKeys.map (fun k => (k,0)))

private theorem coeff_val (r : FixedRow) (g : List ℕ) (t : Fin 4 → ℝ) :
    weightedValue (coeffRow r g) (sym t) = sym (fun j => (r.lo:ℝ)+((r.hi:ℝ)-r.lo)*t j) g := by
  rw [coeffRow,treed_val,append_value,translate_value]
  simp [weightedValue,List.map_map,Function.comp_def]

private def foldedDen : List (Weighted (List ℕ)) → ℕ
  | [] => 1
  | e::es => (commonDen e).lcm (foldedDen es)

private theorem folded_pos (ts : List (Weighted (List ℕ))) : 0 < foldedDen ts := by
  induction ts with
  | nil => decide
  | cons a ts ih => exact Nat.lcm_pos (den_pos a) ih

private theorem folded_dvd {ts : List (Weighted (List ℕ))} {es : Weighted (List ℕ)} (hr : es∈ts) :
    commonDen es ∣ foldedDen ts := by
  induction ts with
  | nil => simp at hr
  | cons x xs ih =>
    rcases List.mem_cons.mp hr with rfl | h
    · exact Nat.dvd_lcm_left _ _
    · exact dvd_trans (ih h) (Nat.dvd_lcm_right _ _)

structure Projection where
  ready : Bool
  cols : List (List ℤ)
  deriving DecidableEq, Lean.ToExpr

def makeProjection (r : FixedRow) : Projection :=
  let cs := sourceKeys.map (coeffRow r)
  let den := foldedDen cs
  ⟨cs.all (fun e => e.map Prod.fst == unitKeys),cs.map (fun e => integerWeights e den)⟩

noncomputable def projectionPass (r : FixedRow) (P : Projection) : Bool :=
  P.ready && (List.finRange 13).all fun i =>
    let es := fastHead r i
    es.map Prod.fst == sourceKeys &&
      unitSign (projected unitKeys.length P.cols (integerWeights es (commonDen es)))

attribute [local irreducible] fastHead sourceKeys unitKeys

theorem projection_score (r : FixedRow) (hr : r ∈ fixedRows) (P : Projection) (eq : P=makeProjection r)
    (ok : projectionPass r P = true) : ScoreBound r := by
  subst P
  have pars := parameters r hr
  apply head_nonneg_score r (bounded r pars.2.2.2.1 pars.2.2.2.2)
  intro i z hz
  obtain ⟨ready,head⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨keys,passed⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp head i (List.mem_finRange i))
  have hkeys := beq_iff_eq.mp keys
  choose t ht hzt using fun j => Bernstein.mix_interval (hz j)
  have h := unitSign_sound _ passed t ht
  let den := foldedDen (sourceKeys.map (coeffRow r))
  let col (g : List ℕ) := integerWeights (coeffRow r g) den
  have shape (g : List ℕ) (hg : g ∈ sourceKeys) : (coeffRow r g).map Prod.fst = unitKeys :=
    beq_iff_eq.mp (List.all_eq_true.mp ready _ (List.mem_map.mpr ⟨g,hg,rfl⟩))
  have lens (g : List ℕ) (hg : g ∈ sourceKeys) : (col g).length = unitKeys.length := by
    change ((coeffRow r g).map _).length = _
    rw [←shape g hg,List.length_map,List.length_map]
  have vf (g : List ℕ) (hg : g ∈ sourceKeys) : integerValue (sym t) unitKeys (col g) = den * sym z g := by
    rw [←shape g hg]
    change integerValue (sym t) _ (integerWeights _ den) = _
    rw [integerWeights_value _ _ _ (fun e he => dvd_trans (den_mem he) (folded_dvd (List.mem_map.mpr ⟨g,hg,rfl⟩))), coeff_val]
    have htz : (fun j => (r.lo:ℝ)+((r.hi:ℝ)-r.lo)*t j) = z := by funext j; simpa [mul_comm] using hzt j
    rw [htz]
  have cp : (makeProjection r).cols = sourceKeys.map col := by simp [makeProjection,col,den,Function.comp_def]
  rw [cp,projected_value (sym t) unitKeys sourceKeys _ col (sym z) (den:ℝ) lens vf,←hkeys] at h
  rw [integerWeights_value _ _ _ (fun _ => den_mem),head_eq] at h
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h (by exact_mod_cast folded_pos _)) (by exact_mod_cast den_pos _)

end MMSFormal.MomentTwelve.Fixed
