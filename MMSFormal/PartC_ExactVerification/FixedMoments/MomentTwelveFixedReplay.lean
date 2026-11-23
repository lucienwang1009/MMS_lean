import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedPacked
import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedDomain

namespace MMSFormal.MomentTwelve.Fixed
open Finset Archive OneMark.Continuous.Linear
open OneMark.Continuous (scaledWeight)

def masks : List (Fin 4 → Bool) :=
  [false,true].flatMap fun a => [false,true].flatMap fun b =>
    [false,true].flatMap fun c => [false,true].map fun d => ![a,b,c,d]

private theorem mask_mem (m : Fin 4 → Bool) : m ∈ masks := by
  have b (x : Bool) : x ∈ [false,true] := by cases x <;> simp
  refine List.mem_flatMap.mpr ⟨m 0,b _,List.mem_flatMap.mpr ⟨m 1,b _,List.mem_flatMap.mpr
    ⟨m 2,b _,List.mem_map.mpr ⟨m 3,b _,?_⟩⟩⟩⟩
  funext i; fin_cases i <;> rfl

def tileLo (r : FixedRow) (m : Fin 4 → Bool) (i : Fin 4) : ℚ :=
  if r.splits = 2 ∧ m i = true then (r.lo+r.hi)/2 else r.lo

def tileHi (r : FixedRow) (m : Fin 4 → Bool) (i : Fin 4) : ℚ :=
  if r.splits = 2 ∧ m i = false then (r.lo+r.hi)/2 else r.hi

def tiles (r : FixedRow) : List (Fin 4 → Bool) :=
  if r.splits = 2 then masks else [fun _ => false]

theorem tile_cover (r : FixedRow) (z : Fin 4 → ℝ) (h : ∀ i, (r.lo:ℝ) ≤ z i ∧ z i ≤ (r.hi:ℝ)) :
    ∃ m ∈ tiles r, ∀ i, (tileLo r m i:ℝ) ≤ z i ∧ z i ≤ (tileHi r m i:ℝ) := by
  classical
  by_cases split : r.splits = 2
  · let m (i : Fin 4) : Bool := decide ((((r.lo+r.hi)/2:ℚ):ℝ) < z i)
    refine ⟨m,by simpa [tiles,split] using mask_mem m,?_⟩
    intro i
    by_cases lt : (((r.lo+r.hi)/2:ℚ):ℝ) < z i
    · simpa only [tileLo,tileHi,m,split,lt,decide_true,true_and,if_true,Bool.true_eq_false,
        if_false] using And.intro lt.le (h i).2
    · simpa only [tileLo,tileHi,m,split,lt,decide_false,true_and,if_true,Bool.false_eq_true,
        if_false] using And.intro (h i).1 (le_of_not_gt lt)
  · exact ⟨fun _ => false,by simp [tiles,split],fun i => by simpa [tileLo,tileHi,split] using h i⟩

def boxPass (r : FixedRow) (m : Fin 4 → Bool) : Bool :=
  let keys := (headRow r 0).map Prod.fst
  let pre := prepare fixedBounds (keys.map (symExpr (tileLo r m) (tileHi r m)))
  (List.finRange 13).all fun i =>
    let es := headRow r i
    es.map Prod.fst == keys && check pre (es.map fun e => scaledWeight e.2 (commonDen es))

def rowPass (r : FixedRow) : Bool := (tiles r).all (boxPass r)

theorem boxPass_sound (r : FixedRow) (m : Fin 4 → Bool) (ok : boxPass r m = true) (i : Fin 13) :
    testBox (tileLo r m) (tileHi r m) (headRow r i) = true := by
  have check := List.all_eq_true.mp ok i (List.mem_finRange i)
  simp only [Bool.and_eq_true,beq_iff_eq] at check
  unfold testBox
  have h := check.2
  rw [←check.1] at h
  simpa only [List.map_map, Function.comp_def] using h

theorem rowPass_sound (r : FixedRow) (hr : r ∈ fixedRows) (ok : rowPass r = true) : ScoreBound r := by
  have pars := parameters r hr
  apply head_nonneg_score r (bounded r pars.2.2.2.1 pars.2.2.2.2)
  intro i z hz
  obtain ⟨m,hm,cover⟩ := tile_cover r z hz
  exact testBox_sound _ _ _ (boxPass_sound r m (List.all_eq_true.mp ok m hm) i) z cover

end MMSFormal.MomentTwelve.Fixed
