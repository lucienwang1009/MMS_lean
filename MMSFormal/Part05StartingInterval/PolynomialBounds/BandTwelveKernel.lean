import MMSFormal.PartC_ExactVerification.BandMoments.BandTwelveBatch

namespace MMSFormal.MomentTwelve.Band

/-- Check each group in its own kernel declaration so a completed group can
release the intermediate integer expressions before elaborating the next one. -/
macro "check_draw_blocks " p:ident " as " h:ident : command =>
  `(section
    private theorem block0 : Packed.block $p 0 = true := by decide +kernel
    private theorem block1 : Packed.block $p 1 = true := by decide +kernel
    private theorem block2 : Packed.block $p 2 = true := by decide +kernel
    private theorem block3 : Packed.block $p 3 = true := by decide +kernel
    private theorem block4 : Packed.block $p 4 = true := by decide +kernel
    private theorem block5 : Packed.block $p 5 = true := by decide +kernel
    private theorem block6 : Packed.block $p 6 = true := by decide +kernel
    private theorem block7 : Packed.block $p 7 = true := by decide +kernel
    private theorem block8 : Packed.block $p 8 = true := by decide +kernel
    private theorem block9 : Packed.block $p 9 = true := by decide +kernel
    private theorem block10 : Packed.block $p 10 = true := by decide +kernel
    private theorem block11 : Packed.block $p 11 = true := by decide +kernel
    private theorem block12 : Packed.block $p 12 = true := by decide +kernel
    private theorem block13 : Packed.block $p 13 = true := by decide +kernel
    private theorem block14 : Packed.block $p 14 = true := by decide +kernel
    private theorem block15 : Packed.block $p 15 = true := by decide +kernel
    private theorem block16 : Packed.block $p 16 = true := by decide +kernel
    private theorem block17 : Packed.block $p 17 = true := by decide +kernel
    private theorem block18 : Packed.block $p 18 = true := by decide +kernel
    private theorem block19 : Packed.block $p 19 = true := by decide +kernel
    private theorem block20 : Packed.block $p 20 = true := by decide +kernel
    private theorem block21 : Packed.block $p 21 = true := by decide +kernel
    private theorem block22 : Packed.block $p 22 = true := by decide +kernel
    private theorem block23 : Packed.block $p 23 = true := by decide +kernel
    private theorem block24 : Packed.block $p 24 = true := by decide +kernel
    private theorem block25 : Packed.block $p 25 = true := by decide +kernel
    private theorem block26 : Packed.block $p 26 = true := by decide +kernel
    private theorem block27 : Packed.block $p 27 = true := by decide +kernel
    private theorem block28 : Packed.block $p 28 = true := by decide +kernel
    private theorem block29 : Packed.block $p 29 = true := by decide +kernel
    private theorem block30 : Packed.block $p 30 = true := by decide +kernel
    private theorem block31 : Packed.block $p 31 = true := by decide +kernel
    private theorem block32 : Packed.block $p 32 = true := by decide +kernel
    private theorem block33 : Packed.block $p 33 = true := by decide +kernel
    private theorem block34 : Packed.block $p 34 = true := by decide +kernel
    private theorem block35 : Packed.block $p 35 = true := by decide +kernel
    private theorem block36 : Packed.block $p 36 = true := by decide +kernel
    private theorem block37 : Packed.block $p 37 = true := by decide +kernel
    private theorem block38 : Packed.block $p 38 = true := by decide +kernel
    private theorem block39 : Packed.block $p 39 = true := by decide +kernel
    private theorem block40 : Packed.block $p 40 = true := by decide +kernel
    private theorem block41 : Packed.block $p 41 = true := by decide +kernel
    private theorem block42 : Packed.block $p 42 = true := by decide +kernel
    private theorem block43 : Packed.block $p 43 = true := by decide +kernel
    private theorem block44 : Packed.block $p 44 = true := by decide +kernel
    private theorem block45 : Packed.block $p 45 = true := by decide +kernel
    private theorem block46 : Packed.block $p 46 = true := by decide +kernel
    private theorem block47 : Packed.block $p 47 = true := by decide +kernel
    private theorem block48 : Packed.block $p 48 = true := by decide +kernel
    private theorem block49 : Packed.block $p 49 = true := by decide +kernel
    private theorem block50 : Packed.block $p 50 = true := by decide +kernel
    private theorem block51 : Packed.block $p 51 = true := by decide +kernel
    private theorem block52 : Packed.block $p 52 = true := by decide +kernel
    private theorem block53 : Packed.block $p 53 = true := by decide +kernel
    private theorem block54 : Packed.block $p 54 = true := by decide +kernel
    private theorem block55 : Packed.block $p 55 = true := by decide +kernel
    private theorem block56 : Packed.block $p 56 = true := by decide +kernel
    private theorem block57 : Packed.block $p 57 = true := by decide +kernel
    private theorem block58 : Packed.block $p 58 = true := by decide +kernel
    private theorem block59 : Packed.block $p 59 = true := by decide +kernel
    private theorem block60 : Packed.block $p 60 = true := by decide +kernel
    private theorem block61 : Packed.block $p 61 = true := by decide +kernel
    private theorem block62 : Packed.block $p 62 = true := by decide +kernel
    private theorem $h : ∀ i, Packed.block $p i = true := by
      intro i
      fin_cases i
      · exact block0
      · exact block1
      · exact block2
      · exact block3
      · exact block4
      · exact block5
      · exact block6
      · exact block7
      · exact block8
      · exact block9
      · exact block10
      · exact block11
      · exact block12
      · exact block13
      · exact block14
      · exact block15
      · exact block16
      · exact block17
      · exact block18
      · exact block19
      · exact block20
      · exact block21
      · exact block22
      · exact block23
      · exact block24
      · exact block25
      · exact block26
      · exact block27
      · exact block28
      · exact block29
      · exact block30
      · exact block31
      · exact block32
      · exact block33
      · exact block34
      · exact block35
      · exact block36
      · exact block37
      · exact block38
      · exact block39
      · exact block40
      · exact block41
      · exact block42
      · exact block43
      · exact block44
      · exact block45
      · exact block46
      · exact block47
      · exact block48
      · exact block49
      · exact block50
      · exact block51
      · exact block52
      · exact block53
      · exact block54
      · exact block55
      · exact block56
      · exact block57
      · exact block58
      · exact block59
      · exact block60
      · exact block61
      · exact block62
  end)

end MMSFormal.MomentTwelve.Band
