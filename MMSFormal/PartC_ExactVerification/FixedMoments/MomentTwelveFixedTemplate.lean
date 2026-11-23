import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedProjection
import Lean.Elab.Term

namespace MMSFormal.MomentTwelve.Fixed
open Archive
open private den_mem den_pos from MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedPacked
open private head_eq from MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedTrie
open private scaledWeight_cast from MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkFast
open private axisCoefficient from MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveAffineDraw

/-- One binomial term of a translated symmetrized monomial. -/
structure BinomialPart where
  key : List ℕ
  choices : ℕ
  lowPow : ℕ
  widthPow : ℕ
  deriving DecidableEq, Lean.ToExpr

def coordinateParts (g : List ℕ) : List BinomialPart :=
  let m (i : ℕ) := g.getD i 0
  (List.range (m 0+1)).flatMap fun a => (List.range (m 1+1)).flatMap fun b =>
    (List.range (m 2+1)).flatMap fun c => (List.range (m 3+1)).map fun d =>
      ⟨[a,b,c,d],(m 0).choose a * (m 1).choose b * (m 2).choose c * (m 3).choose d,
       (m 0-a)+(m 1-b)+(m 2-c)+(m 3-d),a+b+c+d⟩

def BinomialPart.scalar (p : BinomialPart) (lo hi : ℚ) : ℚ :=
  p.choices*lo^p.lowPow*(hi-lo)^p.widthPow

private theorem coordinateParts_value (lo hi : ℚ) (g : List ℕ) :
    translateGroup lo hi g = (coordinateParts g).map (fun a => (a.key,a.scalar lo hi)) := by
  simp only [coordinateParts,translateGroup,List.map_flatMap,List.map_map,Function.comp_def]
  apply List.flatMap_congr
  intro a _
  apply List.flatMap_congr
  intro b _
  apply List.flatMap_congr
  intro c _
  apply List.map_congr_left
  intro d _
  simp only [axisCoefficient,BinomialPart.scalar,pow_add,Nat.cast_mul]
  congr 1
  ring

abbrev Template := List (List (List BinomialPart))

private def partRow (g : List ℕ) : List (List BinomialPart) :=
  unitKeys.map fun k => (coordinateParts g).filter fun a => a.key == k

private def buildTemplate : Template := sourceKeys.map partRow

open Lean Elab Term in
elab "binomial_template% " t:term : term => do
  let data ← unsafe evalTerm Template (mkConst ``Template) t
  return toExpr data

set_option maxRecDepth 200000
set_option maxHeartbeats 0
set_option Elab.async false

private def saved : Template := binomial_template% buildTemplate

private theorem saved_eq : saved = buildTemplate := by decide +kernel

private theorem shapeCheck : sourceKeys.all (fun g =>
    decide ((partRow g).flatten.Perm (coordinateParts g)) &&
    (coordinateParts g).all (fun p => decide (p.lowPow+p.widthPow ≤ 10))) = true := by decide +kernel

private def baseDen (r : FixedRow) := r.lo.den.lcm (r.hi-r.lo).den
private def endpoint (q : ℚ) (d : ℕ) := OneMark.Continuous.scaledWeight q d

private def BinomialPart.integer (r : FixedRow) (p : BinomialPart) : ℤ :=
  let d := baseDen r
  p.choices*(endpoint r.lo d)^p.lowPow*(endpoint (r.hi-r.lo) d)^p.widthPow*
    (d:ℤ)^(10-(p.lowPow+p.widthPow))

private theorem part_value (r : FixedRow) (p : BinomialPart) (h : p.lowPow+p.widthPow ≤ 10) :
    (BinomialPart.integer r p:ℝ) = (baseDen r:ℝ)^10*(p.scalar r.lo r.hi:ℝ) := by
  have hl : (endpoint r.lo (baseDen r):ℝ) = (baseDen r:ℝ)*(r.lo:ℝ) :=
    scaledWeight_cast _ _ (Nat.dvd_lcm_left _ _)
  have hw : (endpoint (r.hi-r.lo) (baseDen r):ℝ) = (baseDen r:ℝ)*((r.hi-r.lo:ℚ):ℝ) :=
    scaledWeight_cast _ _ (Nat.dvd_lcm_right _ _)
  simp only [BinomialPart.integer,Int.cast_mul,Int.cast_natCast,Int.cast_pow,
    hl,hw,BinomialPart.scalar,Rat.cast_mul,
    Rat.cast_natCast,Rat.cast_pow,Rat.cast_sub,mul_pow]
  have power : (baseDen r:ℝ)^p.lowPow * (baseDen r:ℝ)^p.widthPow *
      (baseDen r:ℝ)^(10-(p.lowPow+p.widthPow)) = (baseDen r:ℝ)^10 := by
    rw [←pow_add,←pow_add,Nat.add_sub_of_le h]
  linear_combination (p.choices:ℝ)*(r.lo:ℝ)^p.lowPow*((r.hi:ℝ)-r.lo)^p.widthPow * power

private def directCols (r : FixedRow) : List (List ℤ) :=
  saved.map fun row => row.map (fun xs => (xs.map (BinomialPart.integer r)).sum)

private theorem sum_named (Y : List ℕ → ℝ) (f : BinomialPart → ℤ) (k : List ℕ)
    (ts : List BinomialPart) (h : ∀ p∈ts,p.key=k) :
    ((ts.map f).sum:ℤ)*Y k = ((ts.map fun p => (f p:ℝ)*Y p.key).sum:ℝ) := by
  induction ts with
  | nil => simp
  | cons p ts ih =>
    have hp := h p (.head _)
    simp only [List.map_cons,List.sum_cons,Int.cast_add,add_mul,hp,ih (fun a ha => h a (.tail _ ha))]

private theorem by_key (ks : List (List ℕ)) (ts : List BinomialPart) (Y : List ℕ → ℝ) (f : BinomialPart → ℤ) :
    integerValue Y ks (ks.map (fun k => ((ts.filter (fun a => a.key == k)).map f).sum)) =
      (((ks.map (fun k => ts.filter (fun a => a.key == k))).flatten).map (fun p => (f p:ℝ)*Y p.key)).sum := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.map_cons,integerValue,List.flatten_cons,List.map_append,List.sum_append,ih]
    congr 1
    apply sum_named
    intro p hp
    exact beq_iff_eq.mp (List.mem_filter.mp hp).2

private theorem column_value (r : FixedRow) (g : List ℕ) (hg : g∈sourceKeys) (t : Fin 4 → ℝ) :
    integerValue (sym t) unitKeys ((partRow g).map (fun xs => (xs.map (BinomialPart.integer r)).sum)) =
      (baseDen r:ℝ)^10 * sym (fun j => (r.lo:ℝ)+((r.hi:ℝ)-r.lo)*t j) g := by
  have shapes := List.all_eq_true.mp shapeCheck g hg
  simp only [Bool.and_eq_true,decide_eq_true_eq] at shapes
  have bound (p : BinomialPart) (hp : p∈coordinateParts g) : p.lowPow+p.widthPow ≤ 10 :=
    of_decide_eq_true (List.all_eq_true.mp shapes.2 p hp)
  unfold partRow
  simp only [List.map_map,Function.comp_def]
  rw [by_key]
  change (((partRow g).flatten).map _).sum = _
  rw [(shapes.1.map _).sum_eq,←translate_value,coordinateParts_value]
  simp only [weightedValue,List.map_map,Function.comp_def,←List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  dsimp
  rw [part_value r p (bound p hp)]
  ring

noncomputable def directPass (r : FixedRow) : Bool :=
  let cols := directCols r
  (List.finRange 13).all fun i =>
    let es := fastHead r i
    es.map Prod.fst == sourceKeys &&
      unitSign (projected unitKeys.length cols (integerWeights es (commonDen es)))

attribute [local irreducible] fastHead sourceKeys unitKeys saved

theorem direct_score (r : FixedRow) (hr : r∈fixedRows) (ok : directPass r = true) : ScoreBound r := by
  have pars := parameters r hr
  apply head_nonneg_score r (bounded r pars.2.2.2.1 pars.2.2.2.2)
  intro i z hz
  obtain ⟨keys,passed⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok i (List.mem_finRange i))
  have hkeys := beq_iff_eq.mp keys
  choose t ht hzt using fun j => Bernstein.mix_interval (hz j)
  have h := unitSign_sound _ passed t ht
  let cols g := (partRow g).map (fun xs => (xs.map (BinomialPart.integer r)).sum)
  have lens (g : List ℕ) (_hg : g∈sourceKeys) : (cols g).length = unitKeys.length := by
    simp [cols,partRow]
  have htz : (fun j => (r.lo:ℝ)+((r.hi:ℝ)-r.lo)*t j) = z := by
    funext j
    simpa [mul_comm] using hzt j
  have vf (g : List ℕ) (hg : g∈sourceKeys) : integerValue (sym t) unitKeys (cols g) =
      (baseDen r:ℝ)^10 * sym z g := by
    simpa only [cols,htz] using column_value r g hg t
  have cp : directCols r = sourceKeys.map cols := by
    simp only [directCols,saved_eq,buildTemplate,List.map_map,Function.comp_def,cols]
  rw [cp,projected_value (sym t) unitKeys sourceKeys _ cols (sym z) _ lens vf,←hkeys] at h
  rw [integerWeights_value _ _ _ (fun _ => den_mem),head_eq] at h
  have dn : 0 < (baseDen r:ℝ) := by exact_mod_cast Nat.lcm_pos r.lo.den_pos (r.hi-r.lo).den_pos
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_right h (pow_pos dn _)) (by exact_mod_cast den_pos _)

end MMSFormal.MomentTwelve.Fixed
