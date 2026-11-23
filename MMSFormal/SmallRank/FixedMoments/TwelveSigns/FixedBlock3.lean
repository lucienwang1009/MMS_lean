import MMSFormal.PartC_ExactVerification.Minorants.TwelveSigns.Common

namespace MMSFormal.MomentTwelve.Archive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def fixedBlock3Part0 : List FixedRow :=
  [f29k7r2, f29k7r3, f29k7r4]

private theorem fixedBlock3Part0_pass : fixedBlock3Part0.all FixedRow.passes = true := by decide +kernel

private def fixedBlock3Part1 : List FixedRow :=
  [f29k7r5, f29k7r6, f29k7r7]

private theorem fixedBlock3Part1_pass : fixedBlock3Part1.all FixedRow.passes = true := by decide +kernel

private def fixedBlock3Part2 : List FixedRow :=
  [f29k7r8, f29k7r9, f29k7r10]

private theorem fixedBlock3Part2_pass : fixedBlock3Part2.all FixedRow.passes = true := by decide +kernel

private def fixedBlock3Part3 : List FixedRow :=
  [f29k7r11, f29k7r12, f29k7r13]

private theorem fixedBlock3Part3_pass : fixedBlock3Part3.all FixedRow.passes = true := by decide +kernel

private def fixedBlock3Part4 : List FixedRow :=
  [f29k7r14, f29k7r15, f29k7r16]

private theorem fixedBlock3Part4_pass : fixedBlock3Part4.all FixedRow.passes = true := by decide +kernel

private def fixedBlock3Part5 : List FixedRow :=
  [f29k7r17, f22k7r0, f30k7r0]

private theorem fixedBlock3Part5_pass : fixedBlock3Part5.all FixedRow.passes = true := by decide +kernel

private def fixedBlock3Part6 : List FixedRow :=
  [f30k7r1, f30k7r2, f30k7r3]

private theorem fixedBlock3Part6_pass : fixedBlock3Part6.all FixedRow.passes = true := by decide +kernel

private def fixedBlock3Part7 : List FixedRow :=
  [f30k7r4, f30k7r5, f30k7r6]

private theorem fixedBlock3Part7_pass : fixedBlock3Part7.all FixedRow.passes = true := by decide +kernel

private def fixedBlock3Part8 : List FixedRow :=
  [f30k7r7, f30k7r8, f30k7r9]

private theorem fixedBlock3Part8_pass : fixedBlock3Part8.all FixedRow.passes = true := by decide +kernel

private def fixedBlock3Part9 : List FixedRow :=
  [f30k7r10, f30k7r11, f30k7r12]

private theorem fixedBlock3Part9_pass : fixedBlock3Part9.all FixedRow.passes = true := by decide +kernel

private def fixedBlock3Part10 : List FixedRow :=
  [f30k7r13, f30k7r14]

private theorem fixedBlock3Part10_pass : fixedBlock3Part10.all FixedRow.passes = true := by decide +kernel

def fixedBlock3 : List FixedRow :=
  fixedBlock3Part0 ++ fixedBlock3Part1 ++ fixedBlock3Part2 ++ fixedBlock3Part3 ++ fixedBlock3Part4 ++ fixedBlock3Part5 ++ fixedBlock3Part6 ++ fixedBlock3Part7 ++ fixedBlock3Part8 ++ fixedBlock3Part9 ++ fixedBlock3Part10

theorem fixedBlock3_pass : fixedBlock3.all FixedRow.passes = true := by
  simp only [fixedBlock3,List.all_append,fixedBlock3Part0_pass, fixedBlock3Part1_pass, fixedBlock3Part2_pass, fixedBlock3Part3_pass,
    fixedBlock3Part4_pass, fixedBlock3Part5_pass, fixedBlock3Part6_pass, fixedBlock3Part7_pass,
    fixedBlock3Part8_pass, fixedBlock3Part9_pass, fixedBlock3Part10_pass,Bool.and_self]

end MMSFormal.MomentTwelve.Archive
