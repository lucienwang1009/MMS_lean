import MMSFormal.PartC_ExactVerification.Minorants.TwelveSigns.Common

namespace MMSFormal.MomentTwelve.Archive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def fixedBlock2Part0 : List FixedRow :=
  [f25k6r7, f25k6r8, f25k6r9]

private theorem fixedBlock2Part0_pass : fixedBlock2Part0.all FixedRow.passes = true := by decide +kernel

private def fixedBlock2Part1 : List FixedRow :=
  [f25k6r10, f25k6r11, f25k6r12]

private theorem fixedBlock2Part1_pass : fixedBlock2Part1.all FixedRow.passes = true := by decide +kernel

private def fixedBlock2Part2 : List FixedRow :=
  [f25k6r13, f25k6r14, f25k6r15]

private theorem fixedBlock2Part2_pass : fixedBlock2Part2.all FixedRow.passes = true := by decide +kernel

private def fixedBlock2Part3 : List FixedRow :=
  [f25k6r16, f25k6r17, f19k6r0]

private theorem fixedBlock2Part3_pass : fixedBlock2Part3.all FixedRow.passes = true := by decide +kernel

private def fixedBlock2Part4 : List FixedRow :=
  [f29k6r0, f29k6r1, f29k6r2]

private theorem fixedBlock2Part4_pass : fixedBlock2Part4.all FixedRow.passes = true := by decide +kernel

private def fixedBlock2Part5 : List FixedRow :=
  [f29k6r3, f29k6r4, f29k6r5]

private theorem fixedBlock2Part5_pass : fixedBlock2Part5.all FixedRow.passes = true := by decide +kernel

private def fixedBlock2Part6 : List FixedRow :=
  [f29k6r6, f29k6r7, f29k6r8]

private theorem fixedBlock2Part6_pass : fixedBlock2Part6.all FixedRow.passes = true := by decide +kernel

private def fixedBlock2Part7 : List FixedRow :=
  [f29k6r9, f29k6r10, f29k6r11]

private theorem fixedBlock2Part7_pass : fixedBlock2Part7.all FixedRow.passes = true := by decide +kernel

private def fixedBlock2Part8 : List FixedRow :=
  [f29k6r12, f29k6r13, f29k6r14]

private theorem fixedBlock2Part8_pass : fixedBlock2Part8.all FixedRow.passes = true := by decide +kernel

private def fixedBlock2Part9 : List FixedRow :=
  [f29k6r15, f29k6r16, f29k6r17]

private theorem fixedBlock2Part9_pass : fixedBlock2Part9.all FixedRow.passes = true := by decide +kernel

private def fixedBlock2Part10 : List FixedRow :=
  [f29k7r0, f29k7r1]

private theorem fixedBlock2Part10_pass : fixedBlock2Part10.all FixedRow.passes = true := by decide +kernel

def fixedBlock2 : List FixedRow :=
  fixedBlock2Part0 ++ fixedBlock2Part1 ++ fixedBlock2Part2 ++ fixedBlock2Part3 ++ fixedBlock2Part4 ++ fixedBlock2Part5 ++ fixedBlock2Part6 ++ fixedBlock2Part7 ++ fixedBlock2Part8 ++ fixedBlock2Part9 ++ fixedBlock2Part10

theorem fixedBlock2_pass : fixedBlock2.all FixedRow.passes = true := by
  simp only [fixedBlock2,List.all_append,fixedBlock2Part0_pass, fixedBlock2Part1_pass, fixedBlock2Part2_pass, fixedBlock2Part3_pass,
    fixedBlock2Part4_pass, fixedBlock2Part5_pass, fixedBlock2Part6_pass, fixedBlock2Part7_pass,
    fixedBlock2Part8_pass, fixedBlock2Part9_pass, fixedBlock2Part10_pass,Bool.and_self]

end MMSFormal.MomentTwelve.Archive
