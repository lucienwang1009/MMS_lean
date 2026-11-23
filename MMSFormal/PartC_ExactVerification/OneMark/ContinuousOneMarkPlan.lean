import MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkBoxes

namespace MMSFormal.OneMark.Continuous
open Split

def drawQuarters : Split :=
  node .leftDraw (node .rightDraw leaf leaf) (node .rightDraw leaf leaf)

/-- The second positive middle row needs finer resolution near the two corners
where both residual draws lie in the same half of the support. -/
def refinedDraws : Split :=
  node .leftDraw
    (node .rightDraw (node .leftDraw leaf leaf) leaf)
    (node .rightDraw leaf (node .leftDraw leaf (node .rightDraw leaf leaf)))

def plans : List (Row × Split) :=
  [(mid1,drawQuarters), (mid2,refinedDraws), (mid3,drawQuarters),
   (mid4,drawQuarters), (mid5,drawQuarters),
   (upperA1,drawQuarters), (upperA2,drawQuarters), (upperA3,drawQuarters),
   (upperA4,drawQuarters), (upperA5,drawQuarters),
   (upperB1,drawQuarters), (upperB2,drawQuarters), (upperB3,drawQuarters),
   (upperB4,drawQuarters), (upperB5,drawQuarters)]

theorem plan_rows : plans.map Prod.fst = rows := rfl

end MMSFormal.OneMark.Continuous
