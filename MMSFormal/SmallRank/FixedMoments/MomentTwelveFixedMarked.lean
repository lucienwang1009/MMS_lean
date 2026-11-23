import MMSFormal.SmallRank.FixedMoments.MomentTwelveFixedPhysical
import MMSFormal.SmallRank.FixedPairs.FixedSelection
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch00
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch01
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch02
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch03
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch04
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch05
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch06
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch07
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch08
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch09
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch10
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch11
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch12
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch13
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch14
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch15
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch16
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch17
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch18
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch19
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch20
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch21
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch22
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch23
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch24
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch25
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch26
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch27
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch28
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch29
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch30
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch31
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch32
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch33
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch34
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch35
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch36
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch37
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch38
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch39
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch40
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch41
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch42
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch43
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch44
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch45
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch46
import MMSFormal.SmallRank.FixedMoments.Twelve.Batch47

namespace MMSFormal.MomentTwelve.Fixed
open Archive MMSFormal.Edition24

set_option maxRecDepth 200000
set_option maxHeartbeats 0

private theorem no_mark (r : FixedRow) (h : r.mark = none) : r ∈ fixedRows → r.mark.isSome = true → ScoreBound r := by
  simp [h]

private theorem smallVerified : MarkedVerified (fixedRows.filter smallRankRow) := by
  rw [show fixedRows.filter smallRankRow =
    [f21k5r0,f21k5r1,f21k5r2,f21k5r3,f21k5r4,f21k5r5,f21k5r6,f21k5r7,f21k5r8,
    f21k5r9,f21k5r10,f21k5r11,f21k5r12,f21k5r13,f21k5r14,f21k5r15,f21k5r16,f21k5r17,
    f21k5r18,f21k5r19,f21k5r20,f22k5r0,f22k5r1,f22k5r2,f22k5r3,f22k5r4,f22k5r5,
    f22k5r6,f22k5r7,f22k5r8,f22k5r9,f22k5r10,f22k5r11,f22k5r12,f22k5r13,f22k5r14,
    f22k5r15,f22k5r16,f22k5r17,f23k5r0,f23k5r1,f23k5r2,f23k5r3,f23k5r4,f23k5r5,
    f23k5r6,f23k5r7,f23k5r8,f23k5r9,f23k5r10,f23k5r11,f23k5r12,f23k5r13,f23k5r14,
    f23k5r15,f23k5r16,f23k5r17,f25k6r0,f25k6r1,f25k6r2,f25k6r3,f25k6r4,f25k6r5,
    f25k6r6,f25k6r7,f25k6r8,f25k6r9,f25k6r10,f25k6r11,f25k6r12,f25k6r13,f25k6r14,
    f25k6r15,f25k6r16,f25k6r17,f19k6r0,f29k6r0,f29k6r1,f29k6r2,f29k6r3,f29k6r4,
    f29k6r5,f29k6r6,f29k6r7,f29k6r8,f29k6r9,f29k6r10,f29k6r11,f29k6r12,f29k6r13,
    f29k6r14,f29k6r15,f29k6r16,f29k6r17,f29k7r0,f29k7r1,f29k7r2,f29k7r3,f29k7r4,
    f29k7r5,f29k7r6,f29k7r7,f29k7r8,f29k7r9,f29k7r10,f29k7r11,f29k7r12,f29k7r13,
    f29k7r14,f29k7r15,f29k7r16,f29k7r17,f22k7r0,f30k7r0,f30k7r1,f30k7r2,f30k7r3,
    f30k7r4,f30k7r5,f30k7r6,f30k7r7,f30k7r8,f30k7r9,f30k7r10,f30k7r11,f30k7r12,
    f30k7r13,f30k7r14,f30k7r15,f30k7r16,f30k7r17,f23k7r0,f31k7r0,f31k7r1,f31k7r2,
    f31k7r3,f31k7r4,f31k7r5,f31k7r6,f31k7r7,f31k7r8,f31k7r9,f31k7r10,f31k7r11,
    f31k7r12,f31k7r13,f31k7r14,f31k7r15,f31k7r16,f31k7r17,f32k7r0,f32k7r1,f32k7r2,
    f32k7r3,f32k7r4,f32k7r5,f32k7r6,f32k7r7,f32k7r8,f32k7r9,f32k7r10,f32k7r11,
    f32k7r12,f32k7r13,f32k7r14,f32k7r15,f32k7r16,f32k7r17,f33k7r0,f33k7r1,f33k7r2,
    f33k7r3,f33k7r4,f33k7r5,f33k7r6,f33k7r7,f33k7r8,f33k7r9,f33k7r10,f33k7r11,
    f33k7r12,f33k7r13,f33k7r14,f33k7r15,f33k7r16,f33k7r17,f34k7r0,f34k7r1,f34k7r2,
    f34k7r3,f34k7r4,f34k7r5,f34k7r6,f34k7r7,f34k7r8,f34k7r9,f34k7r10,f34k7r11,
    f34k7r12,f34k7r13,f34k7r14,f34k7r15,f34k7r16,f34k7r17] from rfl]
  exact ⟨
    fun hr _ => rowPass_sound f21k5r0 hr pass_f21k5r0,
    fun hr _ => rowPass_sound f21k5r1 hr pass_f21k5r1,
    fun hr _ => rowPass_sound f21k5r2 hr pass_f21k5r2,
    fun hr _ => rowPass_sound f21k5r3 hr pass_f21k5r3,
    fun hr _ => rowPass_sound f21k5r4 hr pass_f21k5r4,
    fun hr _ => rowPass_sound f21k5r5 hr pass_f21k5r5,
    fun hr _ => rowPass_sound f21k5r6 hr pass_f21k5r6,
    fun hr _ => rowPass_sound f21k5r7 hr pass_f21k5r7,
    fun hr _ => rowPass_sound f21k5r8 hr pass_f21k5r8,
    fun hr _ => rowPass_sound f21k5r9 hr pass_f21k5r9,
    fun hr _ => rowPass_sound f21k5r10 hr pass_f21k5r10,
    fun hr _ => rowPass_sound f21k5r11 hr pass_f21k5r11,
    fun hr _ => rowPass_sound f21k5r12 hr pass_f21k5r12,
    fun hr _ => rowPass_sound f21k5r13 hr pass_f21k5r13,
    fun hr _ => rowPass_sound f21k5r14 hr pass_f21k5r14,
    fun hr _ => rowPass_sound f21k5r15 hr pass_f21k5r15,
    fun hr _ => rowPass_sound f21k5r16 hr pass_f21k5r16,
    fun hr _ => rowPass_sound f21k5r17 hr pass_f21k5r17,
    fun hr _ => rowPass_sound f21k5r18 hr pass_f21k5r18,
    fun hr _ => rowPass_sound f21k5r19 hr pass_f21k5r19,
    fun hr _ => rowPass_sound f21k5r20 hr pass_f21k5r20,
    no_mark f22k5r0 rfl,
    fun hr _ => rowPass_sound f22k5r1 hr pass_f22k5r1,
    fun hr _ => rowPass_sound f22k5r2 hr pass_f22k5r2,
    fun hr _ => rowPass_sound f22k5r3 hr pass_f22k5r3,
    fun hr _ => rowPass_sound f22k5r4 hr pass_f22k5r4,
    fun hr _ => rowPass_sound f22k5r5 hr pass_f22k5r5,
    fun hr _ => rowPass_sound f22k5r6 hr pass_f22k5r6,
    fun hr _ => rowPass_sound f22k5r7 hr pass_f22k5r7,
    fun hr _ => rowPass_sound f22k5r8 hr pass_f22k5r8,
    fun hr _ => rowPass_sound f22k5r9 hr pass_f22k5r9,
    fun hr _ => rowPass_sound f22k5r10 hr pass_f22k5r10,
    fun hr _ => rowPass_sound f22k5r11 hr pass_f22k5r11,
    fun hr _ => rowPass_sound f22k5r12 hr pass_f22k5r12,
    fun hr _ => rowPass_sound f22k5r13 hr pass_f22k5r13,
    fun hr _ => rowPass_sound f22k5r14 hr pass_f22k5r14,
    fun hr _ => rowPass_sound f22k5r15 hr pass_f22k5r15,
    fun hr _ => rowPass_sound f22k5r16 hr pass_f22k5r16,
    fun hr _ => rowPass_sound f22k5r17 hr pass_f22k5r17,
    no_mark f23k5r0 rfl,
    fun hr _ => rowPass_sound f23k5r1 hr pass_f23k5r1,
    fun hr _ => rowPass_sound f23k5r2 hr pass_f23k5r2,
    fun hr _ => rowPass_sound f23k5r3 hr pass_f23k5r3,
    fun hr _ => rowPass_sound f23k5r4 hr pass_f23k5r4,
    fun hr _ => rowPass_sound f23k5r5 hr pass_f23k5r5,
    fun hr _ => rowPass_sound f23k5r6 hr pass_f23k5r6,
    fun hr _ => rowPass_sound f23k5r7 hr pass_f23k5r7,
    fun hr _ => rowPass_sound f23k5r8 hr pass_f23k5r8,
    fun hr _ => rowPass_sound f23k5r9 hr pass_f23k5r9,
    fun hr _ => rowPass_sound f23k5r10 hr pass_f23k5r10,
    fun hr _ => score_f23k5r11 hr,
    fun hr _ => score_f23k5r12 hr,
    fun hr _ => score_f23k5r13 hr,
    fun hr _ => score_f23k5r14 hr,
    fun hr _ => score_f23k5r15 hr,
    fun hr _ => score_f23k5r16 hr,
    fun hr _ => score_f23k5r17 hr,
    no_mark f25k6r0 rfl,
    fun hr _ => score_f25k6r1 hr,
    fun hr _ => score_f25k6r2 hr,
    fun hr _ => score_f25k6r3 hr,
    fun hr _ => score_f25k6r4 hr,
    fun hr _ => score_f25k6r5 hr,
    fun hr _ => score_f25k6r6 hr,
    fun hr _ => score_f25k6r7 hr,
    fun hr _ => score_f25k6r8 hr,
    fun hr _ => score_f25k6r9 hr,
    fun hr _ => score_f25k6r10 hr,
    fun hr _ => score_f25k6r11 hr,
    fun hr _ => score_f25k6r12 hr,
    fun hr _ => score_f25k6r13 hr,
    fun hr _ => score_f25k6r14 hr,
    fun hr _ => score_f25k6r15 hr,
    fun hr _ => score_f25k6r16 hr,
    fun hr _ => score_f25k6r17 hr,
    no_mark f19k6r0 rfl,
    no_mark f29k6r0 rfl,
    fun hr _ => score_f29k6r1 hr,
    fun hr _ => score_f29k6r2 hr,
    fun hr _ => score_f29k6r3 hr,
    fun hr _ => score_f29k6r4 hr,
    fun hr _ => score_f29k6r5 hr,
    fun hr _ => score_f29k6r6 hr,
    fun hr _ => score_f29k6r7 hr,
    fun hr _ => score_f29k6r8 hr,
    fun hr _ => score_f29k6r9 hr,
    fun hr _ => score_f29k6r10 hr,
    fun hr _ => score_f29k6r11 hr,
    fun hr _ => score_f29k6r12 hr,
    fun hr _ => score_f29k6r13 hr,
    fun hr _ => score_f29k6r14 hr,
    fun hr _ => score_f29k6r15 hr,
    fun hr _ => score_f29k6r16 hr,
    fun hr _ => score_f29k6r17 hr,
    no_mark f29k7r0 rfl,
    fun hr _ => score_f29k7r1 hr,
    fun hr _ => score_f29k7r2 hr,
    fun hr _ => score_f29k7r3 hr,
    fun hr _ => score_f29k7r4 hr,
    fun hr _ => score_f29k7r5 hr,
    fun hr _ => score_f29k7r6 hr,
    fun hr _ => score_f29k7r7 hr,
    fun hr _ => score_f29k7r8 hr,
    fun hr _ => score_f29k7r9 hr,
    fun hr _ => score_f29k7r10 hr,
    fun hr _ => score_f29k7r11 hr,
    fun hr _ => score_f29k7r12 hr,
    fun hr _ => score_f29k7r13 hr,
    fun hr _ => score_f29k7r14 hr,
    fun hr _ => score_f29k7r15 hr,
    fun hr _ => score_f29k7r16 hr,
    fun hr _ => score_f29k7r17 hr,
    no_mark f22k7r0 rfl,
    no_mark f30k7r0 rfl,
    fun hr _ => score_f30k7r1 hr,
    fun hr _ => score_f30k7r2 hr,
    fun hr _ => score_f30k7r3 hr,
    fun hr _ => score_f30k7r4 hr,
    fun hr _ => score_f30k7r5 hr,
    fun hr _ => score_f30k7r6 hr,
    fun hr _ => score_f30k7r7 hr,
    fun hr _ => score_f30k7r8 hr,
    fun hr _ => score_f30k7r9 hr,
    fun hr _ => score_f30k7r10 hr,
    fun hr _ => score_f30k7r11 hr,
    fun hr _ => score_f30k7r12 hr,
    fun hr _ => score_f30k7r13 hr,
    fun hr _ => score_f30k7r14 hr,
    fun hr _ => score_f30k7r15 hr,
    fun hr _ => score_f30k7r16 hr,
    fun hr _ => score_f30k7r17 hr,
    no_mark f23k7r0 rfl,
    no_mark f31k7r0 rfl,
    fun hr _ => score_f31k7r1 hr,
    fun hr _ => score_f31k7r2 hr,
    fun hr _ => score_f31k7r3 hr,
    fun hr _ => score_f31k7r4 hr,
    fun hr _ => score_f31k7r5 hr,
    fun hr _ => score_f31k7r6 hr,
    fun hr _ => score_f31k7r7 hr,
    fun hr _ => score_f31k7r8 hr,
    fun hr _ => score_f31k7r9 hr,
    fun hr _ => score_f31k7r10 hr,
    fun hr _ => score_f31k7r11 hr,
    fun hr _ => score_f31k7r12 hr,
    fun hr _ => score_f31k7r13 hr,
    fun hr _ => score_f31k7r14 hr,
    fun hr _ => score_f31k7r15 hr,
    fun hr _ => score_f31k7r16 hr,
    fun hr _ => score_f31k7r17 hr,
    no_mark f32k7r0 rfl,
    fun hr _ => score_f32k7r1 hr,
    fun hr _ => score_f32k7r2 hr,
    fun hr _ => score_f32k7r3 hr,
    fun hr _ => score_f32k7r4 hr,
    fun hr _ => score_f32k7r5 hr,
    fun hr _ => score_f32k7r6 hr,
    fun hr _ => score_f32k7r7 hr,
    fun hr _ => score_f32k7r8 hr,
    fun hr _ => score_f32k7r9 hr,
    fun hr _ => score_f32k7r10 hr,
    fun hr _ => score_f32k7r11 hr,
    fun hr _ => score_f32k7r12 hr,
    fun hr _ => score_f32k7r13 hr,
    fun hr _ => score_f32k7r14 hr,
    fun hr _ => score_f32k7r15 hr,
    fun hr _ => score_f32k7r16 hr,
    fun hr _ => score_f32k7r17 hr,
    no_mark f33k7r0 rfl,
    fun hr _ => score_f33k7r1 hr,
    fun hr _ => score_f33k7r2 hr,
    fun hr _ => score_f33k7r3 hr,
    fun hr _ => score_f33k7r4 hr,
    fun hr _ => score_f33k7r5 hr,
    fun hr _ => score_f33k7r6 hr,
    fun hr _ => score_f33k7r7 hr,
    fun hr _ => score_f33k7r8 hr,
    fun hr _ => score_f33k7r9 hr,
    fun hr _ => score_f33k7r10 hr,
    fun hr _ => score_f33k7r11 hr,
    fun hr _ => score_f33k7r12 hr,
    fun hr _ => score_f33k7r13 hr,
    fun hr _ => score_f33k7r14 hr,
    fun hr _ => score_f33k7r15 hr,
    fun hr _ => score_f33k7r16 hr,
    fun hr _ => score_f33k7r17 hr,
    no_mark f34k7r0 rfl,
    fun hr _ => score_f34k7r1 hr,
    fun hr _ => score_f34k7r2 hr,
    fun hr _ => score_f34k7r3 hr,
    fun hr _ => score_f34k7r4 hr,
    fun hr _ => score_f34k7r5 hr,
    fun hr _ => score_f34k7r6 hr,
    fun hr _ => score_f34k7r7 hr,
    fun hr _ => score_f34k7r8 hr,
    fun hr _ => score_f34k7r9 hr,
    fun hr _ => score_f34k7r10 hr,
    fun hr _ => score_f34k7r11 hr,
    fun hr _ => score_f34k7r12 hr,
    fun hr _ => score_f34k7r13 hr,
    fun hr _ => score_f34k7r14 hr,
    fun hr _ => score_f34k7r15 hr,
    fun hr _ => score_f34k7r16 hr,
    fun hr _ => score_f34k7r17 hr,
    True.intro⟩

theorem small_marked_score (r : FixedRow) (hr : r ∈ fixedRows)
    (keep : smallRankRow r = true) (mark : r.mark ≠ none) : ScoreBound r :=
  smallVerified.get r (List.mem_filter.mpr ⟨hr,keep⟩) hr (Option.isSome_iff_ne_none.mpr mark)

end MMSFormal.MomentTwelve.Fixed
