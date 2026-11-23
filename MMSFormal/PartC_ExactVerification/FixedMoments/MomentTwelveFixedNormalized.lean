import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveAffineDraw
import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedReplay

namespace MMSFormal.MomentTwelve.Fixed
open Archive OneMark.Continuous.Linear
open OneMark.Continuous (scaledWeight)

def unitKeys : List (List ℕ) :=
  [[0,0,0,0], [0,0,0,1], [0,0,1,0], [0,0,1,1], [0,0,2,0], [0,0,3,0],
   [0,0,4,0], [0,1,0,0], [0,1,0,1], [0,1,1,0], [0,1,1,1], [0,1,2,0],
   [0,1,3,0], [0,1,4,0], [0,2,0,0], [0,2,1,0], [0,2,2,0], [0,2,3,0],
   [0,3,0,0], [0,4,0,0], [0,5,0,0], [0,6,0,0], [0,7,0,0], [1,0,0,0],
   [1,0,0,1], [1,0,1,0], [1,0,1,1], [1,0,2,0], [1,0,3,0], [1,0,4,0],
   [1,1,0,0], [1,1,0,1], [1,1,1,0], [1,1,1,1], [1,1,2,0], [1,1,3,0],
   [1,1,4,0], [1,2,0,0], [1,2,1,0], [1,2,2,0], [1,2,3,0], [1,3,0,0],
   [1,4,0,0], [1,5,0,0], [1,6,0,0], [1,7,0,0], [2,0,0,0], [2,0,1,0],
   [2,0,2,0], [2,1,0,0], [2,1,1,0], [2,1,2,0], [2,2,0,0], [2,2,1,0],
   [2,2,2,0], [2,3,0,0], [2,4,0,0], [2,5,0,0], [2,6,0,0], [3,0,0,0],
   [3,1,0,0], [3,2,0,0], [3,3,0,0], [3,4,0,0], [3,5,0,0], [4,0,0,0],
   [4,1,0,0], [4,2,0,0], [4,3,0,0], [4,4,0,0], [5,0,0,0], [6,0,0,0],
   [7,0,0,0], [8,0,0,0], [9,0,0,0], [10,0,0,0]]

private def translate (lo hi : ℚ) (es : Weighted (List ℕ)) : Weighted (List ℕ) :=
  es.flatMap fun a => (translateGroup lo hi a.1).map fun p => (p.1,a.2*p.2)

def unitRow (r : FixedRow) (i : Fin 13) : Weighted (List ℕ) :=
  combine (translate r.lo r.hi (headRow r i) ++ unitKeys.reverse.map (fun g => (g,0)))

private theorem append_value {β} (as bs : Weighted β) (Y : β → ℝ) :
    weightedValue (as++bs) Y = weightedValue as Y + weightedValue bs Y := by
  simp [weightedValue]

private theorem scale_value {β} (es : Weighted β) (q : ℚ) (Y : β → ℝ) :
    weightedValue (es.map (fun e => (e.1,q*e.2))) Y = (q:ℝ) * weightedValue es Y := by
  induction es with
  | nil => simp [weightedValue]
  | cons a es ih =>
    change ((q*a.2:ℚ):ℝ)*Y a.1 + weightedValue (es.map (fun e => (e.1,q*e.2))) Y = _
    rw [ih]
    simp [weightedValue,mul_add,mul_assoc]

private theorem translated_value (lo hi : ℚ) (es : Weighted (List ℕ)) (t : Fin 4 → ℝ) :
    weightedValue (translate lo hi es) (sym t) =
      weightedValue es (sym (fun i => (lo:ℝ)+((hi:ℝ)-lo)*t i)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    unfold translate
    rw [List.flatMap_cons,append_value,scale_value,translate_value]
    change _ + weightedValue (translate lo hi es) (sym t) = _
    rw [ih]
    rfl

theorem unitRow_value (r : FixedRow) (i : Fin 13) (t : Fin 4 → ℝ) :
    weightedValue (unitRow r i) (sym t) =
      weightedValue (headRow r i) (sym (fun j => (r.lo:ℝ)+((r.hi:ℝ)-r.lo)*t j)) := by
  rw [unitRow,combine_value,append_value,translated_value]
  simp [weightedValue,List.map_map,Function.comp_def]

def unitPrep := prepare fixedBounds (unitKeys.map (symExpr (fun _ => 0) (fun _ => 1)))

def unitPass (r : FixedRow) : Bool := (List.finRange 13).all fun i =>
  let es := unitRow r i
  es.map Prod.fst == unitKeys && check unitPrep (es.map fun e => scaledWeight e.2 (commonDen es))

theorem unitPass_sound (r : FixedRow) (hr : r ∈ fixedRows) (ok : unitPass r = true) : ScoreBound r := by
  have pars := parameters r hr
  apply head_nonneg_score r (bounded r pars.2.2.2.1 pars.2.2.2.2)
  intro i z hz
  choose t ht hzt using fun j => Bernstein.mix_interval (hz j)
  have check := List.all_eq_true.mp ok i (List.mem_finRange i)
  simp only [Bool.and_eq_true,beq_iff_eq] at check
  have good := check.2
  unfold unitPrep at good
  rw [←check.1] at good
  have test : testBox (fun _ => 0) (fun _ => 1) (unitRow r i) = true := by
    simpa only [testBox,List.map_map,Function.comp_def] using good
  have positive := testBox_sound _ _ _ test t (fun j => by simpa using ht j)
  rw [unitRow_value] at positive
  convert positive using 1
  congr 2
  funext j
  simpa [mul_comm] using (hzt j).symm

end MMSFormal.MomentTwelve.Fixed
