import MMSFormal.Part04LargeEntries.PositiveEntry.Odds

namespace MMSFormal.Spectral
open MMS.Sampling

theorem density_range {n k : ℕ} (hk : 2 ≤ k) (lo : 4*k<n) (hi : n<5*k) :
    1/4 ≤ densityOdds n k ∧ densityOdds n k ≤ 1/3 := by
  have pos : (0:ℝ)<(n:ℝ)-k := sub_pos.mpr (by exact_mod_cast (show k<n by omega))
  unfold densityOdds
  constructor
  · apply (div_le_div_iff₀ (by norm_num) pos).mpr
    have h : (n:ℝ)<5*k := by exact_mod_cast hi
    linarith
  · apply (div_le_div_iff₀ pos (by norm_num)).mpr
    have h : 4*(k:ℝ) < n := by exact_mod_cast lo
    linarith

private theorem inc_two_le {m s : ℕ} (hm : 2 ≤ m) (hs : s ≤ m) :
    inclusionRate m s 2 ≤ ((s:ℝ)/m)^2 := by
  have M : (2:ℝ) ≤ m := by exact_mod_cast hm
  have P : (s:ℝ) ≤ m := by exact_mod_cast hs
  have m0 : (0:ℝ)<m := by linarith
  have m1 : (0:ℝ)<(m:ℝ)-1 := by linarith
  rw [inclusionRate,Nat.cast_choose_two,Nat.cast_choose_two]
  rw [div_pow]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_nonneg (show 0≤(m:ℝ)*s by positivity) (sub_nonneg.mpr P)]

theorem strip_eigenvalues {n k : ℕ} (hk : 2 ≤ k) (lo : 4*k<n) :
    eigenvalue (n-1) (k-1) k 1 ≤ (densityOdds n k)^2 ∧
    eigenvalue (n-1) (k-1) k 2 ≤ (densityOdds n k)^4 := by
  have l : n-1-(k-1) = n-k := by omega
  have m : n-1-k = n-k-1 := by omega
  have hnk : (k:ℝ)<n := by exact_mod_cast (show k<n by omega)
  have rn : ((n-k:ℕ):ℝ)=(n:ℝ)-k := by rw [Nat.cast_sub (by omega)]
  have un : ((n-k-1:ℕ):ℝ)=(n:ℝ)-k-1 := by rw [Nat.cast_sub (by omega),rn,Nat.cast_one]
  have kn : ((k-1:ℕ):ℝ)=(k:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have hn : 4*(k:ℝ)<n := by exact_mod_cast lo
  have hh : (2:ℝ)≤k := by exact_mod_cast hk
  have ratio : ((k-1:ℕ):ℝ)/(n-k-1:ℕ) ≤ densityOdds n k := by
    rw [densityOdds,un,kn]
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith only [hn,hh]
  have nonneg : 0≤((k-1:ℕ):ℝ)/(n-k-1:ℕ) := by positivity
  have hq : 0 ≤ densityOdds n k := nonneg.trans ratio
  have rate : ((k:ℝ)/(n-k:ℕ)) = densityOdds n k := by rw [densityOdds,rn]
  unfold eigenvalue
  rw [l,m]
  constructor
  · simpa [inclusionRate,Nat.choose_one_right,rate,pow_two]
      using (mul_le_mul_of_nonneg_left ratio hq)
  · have a := inc_two_le (s:=k) (m:=n-k) (by omega) (by omega)
    have b := inc_two_le (s:=k-1) (m:=n-k-1) (by omega) (by omega)
    rw [rate] at a
    have b' := b.trans ((sq_le_sq₀ nonneg hq).mpr ratio)
    calc
      _ ≤ (densityOdds n k)^2*(densityOdds n k)^2 :=
        mul_le_mul a b' (by unfold inclusionRate; positivity) (sq_nonneg _)
      _ = _ := by ring

private theorem kurtosis_from_polys {v k B : ℝ} (hv : 3 < v)
    (p1 : 0 ≤ B*k*(v-k)*(v-2)*(v-3)-3*(k-1)*(v-k-1)*v*(v-1))
    (p2 : 0 ≤ B*k*(v-k)*(v-2)*(v-3)-v*(v-1)*((v-2)*(v-3)-3*(k-1)*(v-k-1))) :
    3*((k-1)*(v-k-1)/((v-2)*(v-3))) ≤ B*(k*(v-k)/(v*(v-1))) ∧
    1-3*((k-1)*(v-k-1)/((v-2)*(v-3))) ≤ B*(k*(v-k)/(v*(v-1))) := by
  have h0 : 0<v := by linarith
  have h1 : 0<v-1 := by linarith
  have h2 : 0<v-2 := by linarith
  have h3 : 0<v-3 := by linarith
  have a := mul_pos h0 h1
  have b := mul_pos h2 h3
  constructor
  · rw [←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ b a]
    linarith only [p1]
  · have eq : 1-3*((k-1)*(v-k-1)/((v-2)*(v-3))) =
        ((v-2)*(v-3)-3*(k-1)*(v-k-1))/((v-2)*(v-3)) := by
      field_simp <;> ring
    rw [eq,←mul_div_assoc,div_le_div_iff₀ b a]
    linarith only [p2]

private theorem kurtosis13 (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
    let k := x+y+2
    let v := 4*k+x
    3*((k-1)*(v-k-1)/((v-2)*(v-3))) ≤ (13/4)*(k*(v-k)/(v*(v-1))) ∧
      1-3*((k-1)*(v-k-1)/((v-2)*(v-3))) ≤ (13/4)*(k*(v-k)/(v*(v-1))) := by
  apply kurtosis_from_polys (by linarith)
  all_goals ring_nf; positivity

private theorem kurtosis3 (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
    let k := 8*x+8+y
    let v := 4*k+x
    3*((k-1)*(v-k-1)/((v-2)*(v-3))) ≤ 3*(k*(v-k)/(v*(v-1))) ∧
      1-3*((k-1)*(v-k-1)/((v-2)*(v-3))) ≤ 3*(k*(v-k)/(v*(v-1))) := by
  apply kurtosis_from_polys (by linarith)
  all_goals ring_nf; positivity

theorem strip_kurtosis {n k : ℕ} (hk : 2≤k) (lower : 4*k<n) (upper : n<5*k) :
    3*fourthCoeff (n-1) k ≤ 13/4*varianceCoeff (n-1) k ∧
    1-3*fourthCoeff (n-1) k ≤ 13/4*varianceCoeff (n-1) k := by
  let x : ℝ := n-4*(k:ℝ)-1
  let y : ℝ := 5*(k:ℝ)-n-1
  have H : 4*(k:ℝ)+1 ≤ n := by exact_mod_cast lower
  have L : (n:ℝ)+1 ≤ 5*k := by exact_mod_cast upper
  have h := kurtosis13 x y (by dsimp [x]; linarith) (by dsimp [y]; linarith)
  dsimp only at h
  rw [show x+y+2 = (k:ℝ) by dsimp [x,y]; ring,
      show 4*(k:ℝ)+x = ((n-1:ℕ):ℝ) by rw [Nat.cast_sub (by omega),Nat.cast_one]; dsimp [x]; ring] at h
  exact h

theorem dense_kurtosis {n k : ℕ} (hk : 2≤k) (lower : 4*k<n) (hd : 8/25 ≤ densityOdds n k) :
    3*fourthCoeff (n-1) k ≤ 3*varianceCoeff (n-1) k ∧
    1-3*fourthCoeff (n-1) k ≤ 3*varianceCoeff (n-1) k := by
  let x : ℝ := n-4*(k:ℝ)-1
  let y : ℝ := (k:ℝ)-8*x-8
  have H : 4*(k:ℝ)+1 ≤ n := by exact_mod_cast lower
  have L := (div_le_div_iff₀ (by norm_num : (0:ℝ)<25) (by linarith : 0<(n:ℝ)-k)).mp hd
  have h := kurtosis3 x y (by dsimp [x]; linarith) (by dsimp [y,x]; linarith)
  dsimp only at h
  rw [show 8*x+8+y = (k:ℝ) by dsimp [y]; ring,
      show 4*(k:ℝ)+x = ((n-1:ℕ):ℝ) by rw [Nat.cast_sub (by omega),Nat.cast_one]; dsimp [x]; ring] at h
  exact h

end MMSFormal.Spectral
