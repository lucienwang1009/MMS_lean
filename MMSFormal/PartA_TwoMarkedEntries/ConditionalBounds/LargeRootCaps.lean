import MMSFormal.PartA_TwoMarkedEntries.ConditionalBounds.LargeRootScore

namespace MMSFormal.Certificates.LargeRoot

private theorem cap0 {p t : ℝ} (hp : 2/9 ≤ p) (hp' : p ≤ 1/4)
    (ht : 0 ≤ t) (ht' : t ≤ 1/45) :
    0 ≤ (0-1)*(1-4*t)*(1-5*t)+6*(p-1*t)*(1-p-3*t) := by
  let x := 36*(p-2/9)
  let y := 45*t
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hxc : 0 ≤ 1-x := by dsimp [x]; linarith
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hyc : 0 ≤ 1-y := by dsimp [y]; linarith
  calc
    0 ≤ (600*(1-x)^2*(1-y)^2 + 1320*(1-x)^2*y*(1-y) + 704*(1-x)^2*y^2 + 2700*x*(1-x)*(1-y)^2 + 5520*x*(1-x)*y*(1-y) + 2788*x*(1-x)*y^2 + 2025*x^2*(1-y)^2 + 4050*x^2*y*(1-y) + 2009*x^2*y^2)/16200 := by positivity
    _ = _ := by dsimp [x,y]; ring

private theorem cap1 {p t : ℝ} (hp : 2/9 ≤ p) (hp' : p ≤ 1/4)
    (ht : 0 ≤ t) (ht' : t ≤ 1/45) :
    0 ≤ (7/200-1)*(1-4*t)*(1-5*t)+6*(p-2*t)*(1-p-2*t) := by
  let x := 36*(p-2/9)
  let y := 45*t
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hxc : 0 ≤ 1-x := by dsimp [x]; linarith
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hyc : 0 ≤ 1-y := by dsimp [y]; linarith
  calc
    0 ≤ (5835*(1-x)^2*(1-y)^2 + 5703*(1-x)^2*y*(1-y) + 56*(1-x)^2*y^2 + 19170*x*(1-x)*(1-y)^2 + 26406*x*(1-x)*y*(1-y) + 7612*x*(1-x)*y^2 + 12960*x^2*(1-y)^2 + 19953*x^2*y*(1-y) + 7181*x^2*y^2)/81000 := by positivity
    _ = _ := by dsimp [x,y]; ring

private theorem cap2 {p t : ℝ} (hp : 2/9 ≤ p) (hp' : p ≤ 1/4)
    (ht : 0 ≤ t) (ht' : t ≤ 1/45) :
    0 ≤ (13/100-1)*(1-4*t)*(1-5*t)+6*(p-3*t)*(1-p-1*t) := by
  let x := 36*(p-2/9)
  let y := 45*t
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hxc : 0 ≤ 1-x := by dsimp [x]; linarith
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hyc : 0 ≤ 1-y := by dsimp [y]; linarith
  calc
    0 ≤ (4510*(1-x)^2*(1-y)^2 + 4518*(1-x)^2*y*(1-y) + 16*(1-x)^2*y^2 + 11520*x*(1-x)*(1-y)^2 + 14236*x*(1-x)*y*(1-y) + 2732*x*(1-x)*y^2 + 6885*x^2*(1-y)^2 + 9468*x^2*y*(1-y) + 2591*x^2*y^2)/27000 := by positivity
    _ = _ := by dsimp [x,y]; ring


theorem caps_of_pt {p t M D : ℝ} (hp : 2/9 ≤ p) (hp' : p ≤ 1/4)
    (ht : 0 ≤ t) (ht' : t ≤ 1/45) (j : Marks) :
    (branchParameters p t M D j).rho ≤ (branchParameters p t M D j).cap := by
  have hd : 0 < (1-2*t-2*t)*(1-2*t-3*t) := mul_pos (by linarith) (by linarith)
  cases j <;> simp only [BranchParameters.rho,branchParameters] <;>
    rw [← mul_div_assoc] <;>
    first | (apply sub_le_comm.mp; apply (le_div_iff₀ hd).2;
             first | linarith only [cap0 hp hp' ht ht'] | linarith only [cap1 hp hp' ht ht']
                   | linarith only [cap2 hp hp' ht ht'])

end MMSFormal.Certificates.LargeRoot
