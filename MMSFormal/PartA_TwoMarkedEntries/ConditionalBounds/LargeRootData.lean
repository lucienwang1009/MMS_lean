import MMSFormal.PartA_TwoMarkedEntries.ConditionalBounds.LargeRoot
import MMSFormal.Part03Sampling.ConditionalBounds

namespace MMSFormal.Certificates.LargeRoot

inductive Marks | neither | minimumOnly | maximumOnly | both
  deriving DecidableEq, Repr

/-- Integer parameters represent a and b in units of 1/128. -/
inductive Witness
  | zero
  | contact (a b : ℕ)
  | square (a b : ℕ)
  deriving DecidableEq, Repr

def Witness.valid : Witness → Prop
  | .contact a b => 0 < a ∧ 0 < b
  | _ => True

noncomputable def Witness.quartic : Witness → MMS37.Branch.Quartic
  | .zero => ⟨0,0,0,0⟩
  | .contact a b => MMS37.Branch.contact (a/128 : ℝ) (b/128 : ℝ)
  | .square a b => MMS37.Branch.sqQuartic (a/128 : ℝ) (b/128 : ℝ)

theorem Witness.minorant {w : Witness} (hw : w.valid) (x : ℝ) :
    w.quartic.val x ≤ if 0 ≤ x then 1 else 0 := by
  cases w with
  | zero => simp [Witness.quartic,MMS37.Branch.Quartic.val]; split <;> norm_num
  | contact a b =>
    obtain ⟨ha,hb⟩ := hw
    exact MMS37.Branch.contact_minorant (by positivity) (by positivity) x
  | square a b =>
    exact MMS37.Branch.square_minorant (by positivity) (by positivity) x

structure WitnessRow where
  neither : Witness
  minimumOnly : Witness
  maximumOnly : Witness
  both : Witness

def WitnessRow.get (row : WitnessRow) : Marks → Witness
  | .neither => row.neither
  | .minimumOnly => row.minimumOnly
  | .maximumOnly => row.maximumOnly
  | .both => row.both

end MMSFormal.Certificates.LargeRoot
