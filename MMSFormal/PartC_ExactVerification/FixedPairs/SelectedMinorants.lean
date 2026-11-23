import MMSFormal.PartC_ExactVerification.FixedPairs.SelectedRows
import MMSFormal.PartC_ExactVerification.Minorants.TwelveSigns.Common

namespace MMSFormal.Edition24.FixedEight
open MomentTwelve.Archive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Kernel checks on both half-lines for exactly the 25 retained rows. -/
private theorem signs_f37k9r0 : f37k9r0.passes = true := by decide +kernel
private theorem signs_f37k9r1 : f37k9r1.passes = true := by decide +kernel
private theorem signs_f37k9r4 : f37k9r4.passes = true := by decide +kernel
private theorem signs_f38k9r0 : f38k9r0.passes = true := by decide +kernel
private theorem signs_f38k9r1 : f38k9r1.passes = true := by decide +kernel
private theorem signs_f38k9r3 : f38k9r3.passes = true := by decide +kernel
private theorem signs_f40k9r0 : f40k9r0.passes = true := by decide +kernel
private theorem signs_f40k9r1 : f40k9r1.passes = true := by decide +kernel
private theorem signs_f40k9r3 : f40k9r3.passes = true := by decide +kernel
private theorem signs_f41k10r0 : f41k10r0.passes = true := by decide +kernel
private theorem signs_f41k10r1 : f41k10r1.passes = true := by decide +kernel
private theorem signs_f41k10r5 : f41k10r5.passes = true := by decide +kernel
private theorem signs_f43k10r0 : f43k10r0.passes = true := by decide +kernel
private theorem signs_f43k10r1 : f43k10r1.passes = true := by decide +kernel
private theorem signs_f43k10r2 : f43k10r2.passes = true := by decide +kernel
private theorem signs_f43k10r4 : f43k10r4.passes = true := by decide +kernel
private theorem signs_f33k8r0 : f33k8r0.passes = true := by decide +kernel
private theorem signs_f33k8r1 : f33k8r1.passes = true := by decide +kernel
private theorem signs_f33k8r4 : f33k8r4.passes = true := by decide +kernel
private theorem signs_f35k8r0 : f35k8r0.passes = true := by decide +kernel
private theorem signs_f35k8r1 : f35k8r1.passes = true := by decide +kernel
private theorem signs_f35k8r2 : f35k8r2.passes = true := by decide +kernel
private theorem signs_f35k8r4 : f35k8r4.passes = true := by decide +kernel
private theorem signs_f37k8r1 : f37k8r1.passes = true := by decide +kernel
private theorem signs_f37k8r4 : f37k8r4.passes = true := by decide +kernel

theorem pointwise {r : FixedRow} (hr : r ∈ rows) : r.passes = true := by
  have h : rows.all FixedRow.passes = true := by
    simp only [rows, List.all_cons, List.all_nil, Bool.and_self,
      signs_f37k9r0, signs_f37k9r1, signs_f37k9r4, signs_f38k9r0, signs_f38k9r1,
      signs_f38k9r3, signs_f40k9r0, signs_f40k9r1, signs_f40k9r3, signs_f41k10r0,
      signs_f41k10r1, signs_f41k10r5, signs_f43k10r0, signs_f43k10r1, signs_f43k10r2,
      signs_f43k10r4, signs_f33k8r0, signs_f33k8r1, signs_f33k8r4, signs_f35k8r0,
      signs_f35k8r1, signs_f35k8r2, signs_f35k8r4, signs_f37k8r1, signs_f37k8r4]
  exact List.all_eq_true.mp h r hr

end MMSFormal.Edition24.FixedEight
