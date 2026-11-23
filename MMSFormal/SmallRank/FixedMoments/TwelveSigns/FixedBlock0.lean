import MMSFormal.PartC_ExactVerification.Minorants.TwelveSigns.Common

namespace MMSFormal.MomentTwelve.Archive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def fixedBlock0Part0 : List FixedRow :=
  [f21k5r0, f21k5r1, f21k5r2]

private theorem fixedBlock0Part0_pass : fixedBlock0Part0.all FixedRow.passes = true := by decide +kernel

private def fixedBlock0Part1 : List FixedRow :=
  [f21k5r3, f21k5r4, f21k5r5]

private theorem fixedBlock0Part1_pass : fixedBlock0Part1.all FixedRow.passes = true := by decide +kernel

private def fixedBlock0Part2 : List FixedRow :=
  [f21k5r6, f21k5r7, f21k5r8]

private theorem fixedBlock0Part2_pass : fixedBlock0Part2.all FixedRow.passes = true := by decide +kernel

private def fixedBlock0Part3 : List FixedRow :=
  [f21k5r9, f21k5r10, f21k5r11]

private theorem fixedBlock0Part3_pass : fixedBlock0Part3.all FixedRow.passes = true := by decide +kernel

private def fixedBlock0Part4 : List FixedRow :=
  [f21k5r12, f21k5r13, f21k5r14]

private theorem fixedBlock0Part4_pass : fixedBlock0Part4.all FixedRow.passes = true := by decide +kernel

private def fixedBlock0Part5 : List FixedRow :=
  [f21k5r15, f21k5r16, f21k5r17]

private theorem fixedBlock0Part5_pass : fixedBlock0Part5.all FixedRow.passes = true := by decide +kernel

private def fixedBlock0Part6 : List FixedRow :=
  [f21k5r18, f21k5r19, f21k5r20]

private theorem fixedBlock0Part6_pass : fixedBlock0Part6.all FixedRow.passes = true := by decide +kernel

private def fixedBlock0Part7 : List FixedRow :=
  [f22k5r0, f22k5r1, f22k5r2]

private theorem fixedBlock0Part7_pass : fixedBlock0Part7.all FixedRow.passes = true := by decide +kernel

private def fixedBlock0Part8 : List FixedRow :=
  [f22k5r3, f22k5r4, f22k5r5]

private theorem fixedBlock0Part8_pass : fixedBlock0Part8.all FixedRow.passes = true := by decide +kernel

private def fixedBlock0Part9 : List FixedRow :=
  [f22k5r6, f22k5r7, f22k5r8]

private theorem fixedBlock0Part9_pass : fixedBlock0Part9.all FixedRow.passes = true := by decide +kernel

private def fixedBlock0Part10 : List FixedRow :=
  [f22k5r9, f22k5r10]

private theorem fixedBlock0Part10_pass : fixedBlock0Part10.all FixedRow.passes = true := by decide +kernel

def fixedBlock0 : List FixedRow :=
  fixedBlock0Part0 ++ fixedBlock0Part1 ++ fixedBlock0Part2 ++ fixedBlock0Part3 ++ fixedBlock0Part4 ++ fixedBlock0Part5 ++ fixedBlock0Part6 ++ fixedBlock0Part7 ++ fixedBlock0Part8 ++ fixedBlock0Part9 ++ fixedBlock0Part10

theorem fixedBlock0_pass : fixedBlock0.all FixedRow.passes = true := by
  simp only [fixedBlock0,List.all_append,fixedBlock0Part0_pass, fixedBlock0Part1_pass, fixedBlock0Part2_pass, fixedBlock0Part3_pass,
    fixedBlock0Part4_pass, fixedBlock0Part5_pass, fixedBlock0Part6_pass, fixedBlock0Part7_pass,
    fixedBlock0Part8_pass, fixedBlock0Part9_pass, fixedBlock0Part10_pass,Bool.and_self]

end MMSFormal.MomentTwelve.Archive
