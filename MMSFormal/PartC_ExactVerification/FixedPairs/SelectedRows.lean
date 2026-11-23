import MMSFormal.PartC_ExactVerification.Archive.TwelveArchive

namespace MMSFormal.Edition24.FixedEight
open MomentTwelve.Archive

/-- The 25 records of finite.json, in archive order for the 24-page edition. -/
def rows : List FixedRow :=
  [f37k9r0,f37k9r1,f37k9r4, f38k9r0,f38k9r1,f38k9r3,
   f40k9r0,f40k9r1,f40k9r3, f41k10r0,f41k10r1,f41k10r5,
   f43k10r0,f43k10r1,f43k10r2,f43k10r4, f33k8r0,f33k8r1,f33k8r4,
   f35k8r0,f35k8r1,f35k8r2,f35k8r4, f37k8r1,f37k8r4]

theorem rows_length : rows.length = 25 := rfl

set_option maxRecDepth 100000 in
/-- The archive appends the 25 manuscript rows to the original small-rank rows. -/
theorem archival {r : FixedRow} (hr : r ∈ rows) : r ∈ fixedRows := by
  rw [show fixedRows = fixedRows.take 204 ++ rows from rfl]
  exact List.mem_append_right _ hr

end MMSFormal.Edition24.FixedEight
