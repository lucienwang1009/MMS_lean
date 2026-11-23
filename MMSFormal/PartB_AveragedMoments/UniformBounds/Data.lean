import MMSFormal.PartB_AveragedMoments.UniformBounds.Row

namespace MMSFormal.Edition24.Sextic.Uniform

private def p (i : ℕ) : ℚ := 2/9+i/144
private def lower (i j : ℕ) (d e w U : ℚ) (b : ℚ := 5/4) : Row :=
  ⟨p i,p j,11,d,e,7/10,w,U,b,13/4⟩

/-- The 12 rows of the uniform omission table in the order of the manuscript. -/
def row : Fin 12 → Row :=
  ![lower 0 1 (3/2) (8/5) (42/100) (97/100),
    lower 1 2 (3/2) (8/5) (44/100) (98/100),
    lower 2 3 (3/2) (8/5) (45/100) (99/100) (6/5),
    lower 3 4 (3/2) (8/5) (47/100) 1 (6/5),
    lower 0 2 (8/5) (17/10) (47/100) (104/100),
    lower 2 4 (8/5) (17/10) (51/100) (107/100),
    lower 0 2 (17/10) (184/100) (53/100) (117/100),
    lower 2 4 (17/10) (184/100) (58/100) (121/100),
    ⟨4/19,2/9,9,3/2,17/10,3/5,39/100,88/100,5/4,7/2⟩,
    ⟨4/19,2/9,9,17/10,19/10,3/5,49/100,103/100,5/4,13/4⟩,
    ⟨1/5,4/19,8,31/20,17/10,3/5,39/100,86/100,4/3,4⟩,
    ⟨1/5,4/19,8,17/10,189/100,3/5,46/100,99/100,5/4,7/2⟩]

end MMSFormal.Edition24.Sextic.Uniform
