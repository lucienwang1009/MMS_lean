import MMSFormal.PartA_TwoMarkedEntries.LowerRectangles.SecondRectangle
import MMSFormal.PartA_TwoMarkedEntries.LowerRectangles.LargestRows

namespace MMSFormal.Edition24.Largest
open MMSFormal.Certificates.LargeRoot MMSFormal.LowerBand
open Second (Row)
noncomputable section

/-- The largest lower two-mark rectangle, using the smaller-rank MMS theorem
on the both-marks branch below the diagonal. -/
theorem inductive_population {α : Type*} [DecidableEq α] {n k : ℕ}
    (P : Population α n k) (ih : Smaller α n)
    (hM : 3/2≤P.M ∧ P.M≤8/5) (hD : 6/5≤P.D ∧ P.D≤46/25) : (k:ℝ)/n ≤ P.F := by
  have hr := inRoot_of_ranks P.rank P.four P.density hM hD
  obtain ⟨f,_⟩ := residualFrame_supported P (by linarith [hM.1,hD.1])
  rcases le_total P.M P.D with md|dm
  · exact diagonal_frame P.rank P.four f hr md
  let p : ℝ := k/n
  let t : ℝ := 1/n
  have hp : 2/9≤p := hr.p_lo
  have hp' : p≤1/4 := hr.p_hi
  have ht : 0≤t := hr.t_lo
  have h11 : 11*t≤p := hr.rank_floor
  have run (i : Fin 3) (B : (rows i).Contains p t P.M P.D)
      (side : (rows i).boundary=false) : (k:ℝ)/n ≤ P.F :=
    Second.certified_row (rows i) (checked i) (arithmetic i) P f ih
      (by linarith [hM.1]) (by linarith [hD.1]) B (by simpa only [side,Bool.false_eq_true,if_false] using dm)
  by_cases mid : p≤6/25
  · apply run 0 _ rfl
    norm_num [Second.Row.Contains,rows]
    repeat' apply And.intro
    all_goals linarith only [hp,mid,ht,h11,hM.1,hM.2,hD.1,dm]
  · by_cases gap : P.M-P.D≤7/20
    · apply run 1 _ rfl
      norm_num [Second.Row.Contains,rows]
      repeat' apply And.intro
      all_goals linarith only [mid,hp',ht,h11,hM.1,hM.2,hD.1,dm,gap]
    · apply run 2 _ rfl
      norm_num [Second.Row.Contains,rows]
      repeat' apply And.intro
      all_goals linarith only [mid,hp',ht,h11,hM.1,hM.2,hD.1,dm,gap]

end
end MMSFormal.Edition24.Largest
