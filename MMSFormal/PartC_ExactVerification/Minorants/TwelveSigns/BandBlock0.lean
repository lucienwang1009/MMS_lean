import MMSFormal.PartC_ExactVerification.Minorants.TwelveSigns.Common

namespace MMSFormal.MomentTwelve.Archive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def bandBlock0Part0 : List BandRow :=
  [lowerCentral, lowerPos85, lowerPos95]

private theorem bandBlock0Part0_pass : bandBlock0Part0.all BandRow.passes = true := by decide +kernel

private def bandBlock0Part1 : List BandRow :=
  [lowerPos105, lowerPos115, lowerPos125]

private theorem bandBlock0Part1_pass : bandBlock0Part1.all BandRow.passes = true := by decide +kernel

private def bandBlock0Part2 : List BandRow :=
  [lowerPos135, lowerPos145, lowerPos150]

private theorem bandBlock0Part2_pass : bandBlock0Part2.all BandRow.passes = true := by decide +kernel

private def bandBlock0Part3 : List BandRow :=
  [lowerPos155, lowerNeg90, lowerNeg100]

private theorem bandBlock0Part3_pass : bandBlock0Part3.all BandRow.passes = true := by decide +kernel

private def bandBlock0Part4 : List BandRow :=
  [lowerNeg110, lowerNeg120, lowerNeg130]

private theorem bandBlock0Part4_pass : bandBlock0Part4.all BandRow.passes = true := by decide +kernel

private def bandBlock0Part5 : List BandRow :=
  [lowerNeg140]

private theorem bandBlock0Part5_pass : bandBlock0Part5.all BandRow.passes = true := by decide +kernel

private def bandBlock0Part6 : List BandRow :=
  [middleCentral, complementMiddle, complementLower1]

private theorem bandBlock0Part6_pass : bandBlock0Part6.all BandRow.passes = true := by decide +kernel

private def bandBlock0Part7 : List BandRow :=
  [complementLower2, complementLower3]

private theorem bandBlock0Part7_pass : bandBlock0Part7.all BandRow.passes = true := by decide +kernel

def bandBlock0 : List BandRow :=
  bandBlock0Part0 ++ bandBlock0Part1 ++ bandBlock0Part2 ++ bandBlock0Part3 ++ bandBlock0Part4 ++ bandBlock0Part5 ++ bandBlock0Part6 ++ bandBlock0Part7

theorem bandBlock0_pass : bandBlock0.all BandRow.passes = true := by
  simp only [bandBlock0,List.all_append,bandBlock0Part0_pass, bandBlock0Part1_pass, bandBlock0Part2_pass, bandBlock0Part3_pass,
    bandBlock0Part4_pass, bandBlock0Part5_pass, bandBlock0Part6_pass, bandBlock0Part7_pass,Bool.and_self]

end MMSFormal.MomentTwelve.Archive
