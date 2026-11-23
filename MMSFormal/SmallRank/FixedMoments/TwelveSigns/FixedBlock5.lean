import MMSFormal.PartC_ExactVerification.Minorants.TwelveSigns.Common

namespace MMSFormal.MomentTwelve.Archive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def fixedBlock5Part0 : List FixedRow :=
  [f32k7r10, f32k7r11, f32k7r12]

private theorem fixedBlock5Part0_pass : fixedBlock5Part0.all FixedRow.passes = true := by decide +kernel

private def fixedBlock5Part1 : List FixedRow :=
  [f32k7r13, f32k7r14, f32k7r15]

private theorem fixedBlock5Part1_pass : fixedBlock5Part1.all FixedRow.passes = true := by decide +kernel

private def fixedBlock5Part2 : List FixedRow :=
  [f32k7r16, f32k7r17, f33k7r0]

private theorem fixedBlock5Part2_pass : fixedBlock5Part2.all FixedRow.passes = true := by decide +kernel

private def fixedBlock5Part3 : List FixedRow :=
  [f33k7r1, f33k7r2, f33k7r3]

private theorem fixedBlock5Part3_pass : fixedBlock5Part3.all FixedRow.passes = true := by decide +kernel

private def fixedBlock5Part4 : List FixedRow :=
  [f33k7r4, f33k7r5, f33k7r6]

private theorem fixedBlock5Part4_pass : fixedBlock5Part4.all FixedRow.passes = true := by decide +kernel

private def fixedBlock5Part5 : List FixedRow :=
  [f33k7r7, f33k7r8, f33k7r9]

private theorem fixedBlock5Part5_pass : fixedBlock5Part5.all FixedRow.passes = true := by decide +kernel

private def fixedBlock5Part6 : List FixedRow :=
  [f33k7r10, f33k7r11, f33k7r12]

private theorem fixedBlock5Part6_pass : fixedBlock5Part6.all FixedRow.passes = true := by decide +kernel

private def fixedBlock5Part7 : List FixedRow :=
  [f33k7r13, f33k7r14, f33k7r15]

private theorem fixedBlock5Part7_pass : fixedBlock5Part7.all FixedRow.passes = true := by decide +kernel

private def fixedBlock5Part8 : List FixedRow :=
  [f33k7r16, f33k7r17, f34k7r0]

private theorem fixedBlock5Part8_pass : fixedBlock5Part8.all FixedRow.passes = true := by decide +kernel

private def fixedBlock5Part9 : List FixedRow :=
  [f34k7r1, f34k7r2, f34k7r3]

private theorem fixedBlock5Part9_pass : fixedBlock5Part9.all FixedRow.passes = true := by decide +kernel

private def fixedBlock5Part10 : List FixedRow :=
  [f34k7r4, f34k7r5]

private theorem fixedBlock5Part10_pass : fixedBlock5Part10.all FixedRow.passes = true := by decide +kernel

def fixedBlock5 : List FixedRow :=
  fixedBlock5Part0 ++ fixedBlock5Part1 ++ fixedBlock5Part2 ++ fixedBlock5Part3 ++ fixedBlock5Part4 ++ fixedBlock5Part5 ++ fixedBlock5Part6 ++ fixedBlock5Part7 ++ fixedBlock5Part8 ++ fixedBlock5Part9 ++ fixedBlock5Part10

theorem fixedBlock5_pass : fixedBlock5.all FixedRow.passes = true := by
  simp only [fixedBlock5,List.all_append,fixedBlock5Part0_pass, fixedBlock5Part1_pass, fixedBlock5Part2_pass, fixedBlock5Part3_pass,
    fixedBlock5Part4_pass, fixedBlock5Part5_pass, fixedBlock5Part6_pass, fixedBlock5Part7_pass,
    fixedBlock5Part8_pass, fixedBlock5Part9_pass, fixedBlock5Part10_pass,Bool.and_self]

end MMSFormal.MomentTwelve.Archive
