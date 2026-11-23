import MMSFormal.PartC_ExactVerification.Minorants.TwelveSigns.Common

namespace MMSFormal.MomentTwelve.Archive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def fixedBlock1Part0 : List FixedRow :=
  [f22k5r11, f22k5r12, f22k5r13]

private theorem fixedBlock1Part0_pass : fixedBlock1Part0.all FixedRow.passes = true := by decide +kernel

private def fixedBlock1Part1 : List FixedRow :=
  [f22k5r14, f22k5r15, f22k5r16]

private theorem fixedBlock1Part1_pass : fixedBlock1Part1.all FixedRow.passes = true := by decide +kernel

private def fixedBlock1Part2 : List FixedRow :=
  [f22k5r17, f23k5r0, f23k5r1]

private theorem fixedBlock1Part2_pass : fixedBlock1Part2.all FixedRow.passes = true := by decide +kernel

private def fixedBlock1Part3 : List FixedRow :=
  [f23k5r2, f23k5r3, f23k5r4]

private theorem fixedBlock1Part3_pass : fixedBlock1Part3.all FixedRow.passes = true := by decide +kernel

private def fixedBlock1Part4 : List FixedRow :=
  [f23k5r5, f23k5r6, f23k5r7]

private theorem fixedBlock1Part4_pass : fixedBlock1Part4.all FixedRow.passes = true := by decide +kernel

private def fixedBlock1Part5 : List FixedRow :=
  [f23k5r8, f23k5r9, f23k5r10]

private theorem fixedBlock1Part5_pass : fixedBlock1Part5.all FixedRow.passes = true := by decide +kernel

private def fixedBlock1Part6 : List FixedRow :=
  [f23k5r11, f23k5r12, f23k5r13]

private theorem fixedBlock1Part6_pass : fixedBlock1Part6.all FixedRow.passes = true := by decide +kernel

private def fixedBlock1Part7 : List FixedRow :=
  [f23k5r14, f23k5r15, f23k5r16]

private theorem fixedBlock1Part7_pass : fixedBlock1Part7.all FixedRow.passes = true := by decide +kernel

private def fixedBlock1Part8 : List FixedRow :=
  [f23k5r17, f25k6r0, f25k6r1]

private theorem fixedBlock1Part8_pass : fixedBlock1Part8.all FixedRow.passes = true := by decide +kernel

private def fixedBlock1Part9 : List FixedRow :=
  [f25k6r2, f25k6r3, f25k6r4]

private theorem fixedBlock1Part9_pass : fixedBlock1Part9.all FixedRow.passes = true := by decide +kernel

private def fixedBlock1Part10 : List FixedRow :=
  [f25k6r5, f25k6r6]

private theorem fixedBlock1Part10_pass : fixedBlock1Part10.all FixedRow.passes = true := by decide +kernel

def fixedBlock1 : List FixedRow :=
  fixedBlock1Part0 ++ fixedBlock1Part1 ++ fixedBlock1Part2 ++ fixedBlock1Part3 ++ fixedBlock1Part4 ++ fixedBlock1Part5 ++ fixedBlock1Part6 ++ fixedBlock1Part7 ++ fixedBlock1Part8 ++ fixedBlock1Part9 ++ fixedBlock1Part10

theorem fixedBlock1_pass : fixedBlock1.all FixedRow.passes = true := by
  simp only [fixedBlock1,List.all_append,fixedBlock1Part0_pass, fixedBlock1Part1_pass, fixedBlock1Part2_pass, fixedBlock1Part3_pass,
    fixedBlock1Part4_pass, fixedBlock1Part5_pass, fixedBlock1Part6_pass, fixedBlock1Part7_pass,
    fixedBlock1Part8_pass, fixedBlock1Part9_pass, fixedBlock1Part10_pass,Bool.and_self]

end MMSFormal.MomentTwelve.Archive
