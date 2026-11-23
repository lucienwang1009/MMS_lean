import MMSFormal.PartC_ExactVerification.Minorants.TwelveSigns.Common

namespace MMSFormal.MomentTwelve.Archive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def fixedBlock6Part0 : List FixedRow :=
  [f34k7r6, f34k7r7, f34k7r8]

private theorem fixedBlock6Part0_pass : fixedBlock6Part0.all FixedRow.passes = true := by decide +kernel

private def fixedBlock6Part1 : List FixedRow :=
  [f34k7r9, f34k7r10, f34k7r11]

private theorem fixedBlock6Part1_pass : fixedBlock6Part1.all FixedRow.passes = true := by decide +kernel

private def fixedBlock6Part2 : List FixedRow :=
  [f34k7r12, f34k7r13, f34k7r14]

private theorem fixedBlock6Part2_pass : fixedBlock6Part2.all FixedRow.passes = true := by decide +kernel

private def fixedBlock6Part3 : List FixedRow :=
  [f34k7r15, f34k7r16, f34k7r17]

private theorem fixedBlock6Part3_pass : fixedBlock6Part3.all FixedRow.passes = true := by decide +kernel

end MMSFormal.MomentTwelve.Archive
