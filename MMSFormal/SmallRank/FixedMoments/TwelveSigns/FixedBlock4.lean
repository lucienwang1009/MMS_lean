import MMSFormal.PartC_ExactVerification.Minorants.TwelveSigns.Common

namespace MMSFormal.MomentTwelve.Archive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def fixedBlock4Part0 : List FixedRow :=
  [f30k7r15, f30k7r16, f30k7r17]

private theorem fixedBlock4Part0_pass : fixedBlock4Part0.all FixedRow.passes = true := by decide +kernel

private def fixedBlock4Part1 : List FixedRow :=
  [f23k7r0, f31k7r0, f31k7r1]

private theorem fixedBlock4Part1_pass : fixedBlock4Part1.all FixedRow.passes = true := by decide +kernel

private def fixedBlock4Part2 : List FixedRow :=
  [f31k7r2, f31k7r3, f31k7r4]

private theorem fixedBlock4Part2_pass : fixedBlock4Part2.all FixedRow.passes = true := by decide +kernel

private def fixedBlock4Part3 : List FixedRow :=
  [f31k7r5, f31k7r6, f31k7r7]

private theorem fixedBlock4Part3_pass : fixedBlock4Part3.all FixedRow.passes = true := by decide +kernel

private def fixedBlock4Part4 : List FixedRow :=
  [f31k7r8, f31k7r9, f31k7r10]

private theorem fixedBlock4Part4_pass : fixedBlock4Part4.all FixedRow.passes = true := by decide +kernel

private def fixedBlock4Part5 : List FixedRow :=
  [f31k7r11, f31k7r12, f31k7r13]

private theorem fixedBlock4Part5_pass : fixedBlock4Part5.all FixedRow.passes = true := by decide +kernel

private def fixedBlock4Part6 : List FixedRow :=
  [f31k7r14, f31k7r15, f31k7r16]

private theorem fixedBlock4Part6_pass : fixedBlock4Part6.all FixedRow.passes = true := by decide +kernel

private def fixedBlock4Part7 : List FixedRow :=
  [f31k7r17, f32k7r0, f32k7r1]

private theorem fixedBlock4Part7_pass : fixedBlock4Part7.all FixedRow.passes = true := by decide +kernel

private def fixedBlock4Part8 : List FixedRow :=
  [f32k7r2, f32k7r3, f32k7r4]

private theorem fixedBlock4Part8_pass : fixedBlock4Part8.all FixedRow.passes = true := by decide +kernel

private def fixedBlock4Part9 : List FixedRow :=
  [f32k7r5, f32k7r6, f32k7r7]

private theorem fixedBlock4Part9_pass : fixedBlock4Part9.all FixedRow.passes = true := by decide +kernel

private def fixedBlock4Part10 : List FixedRow :=
  [f32k7r8, f32k7r9]

private theorem fixedBlock4Part10_pass : fixedBlock4Part10.all FixedRow.passes = true := by decide +kernel

def fixedBlock4 : List FixedRow :=
  fixedBlock4Part0 ++ fixedBlock4Part1 ++ fixedBlock4Part2 ++ fixedBlock4Part3 ++ fixedBlock4Part4 ++ fixedBlock4Part5 ++ fixedBlock4Part6 ++ fixedBlock4Part7 ++ fixedBlock4Part8 ++ fixedBlock4Part9 ++ fixedBlock4Part10

theorem fixedBlock4_pass : fixedBlock4.all FixedRow.passes = true := by
  simp only [fixedBlock4,List.all_append,fixedBlock4Part0_pass, fixedBlock4Part1_pass, fixedBlock4Part2_pass, fixedBlock4Part3_pass,
    fixedBlock4Part4_pass, fixedBlock4Part5_pass, fixedBlock4Part6_pass, fixedBlock4Part7_pass,
    fixedBlock4Part8_pass, fixedBlock4Part9_pass, fixedBlock4Part10_pass,Bool.and_self]

end MMSFormal.MomentTwelve.Archive
