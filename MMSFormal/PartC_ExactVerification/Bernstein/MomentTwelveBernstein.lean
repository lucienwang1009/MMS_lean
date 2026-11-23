import MMSFormal.Part05StartingInterval.PolynomialBounds.MomentTwelveDraws
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace MMSFormal.MomentTwelve.Bernstein
open Finset

/-- Degree-elevated Bernstein ordinate of a power on a rational interval. -/
def powerControl (N : ℕ) (lo hi : ℚ) (i : Fin (N+1)) (d : ℕ) : ℚ :=
  ∑ j ∈ range (d+1), (d.choose j:ℚ) * lo^(d-j) * (hi-lo)^j *
    ((i.val.choose j:ℚ) / N.choose j)

noncomputable def basis (N : ℕ) (t : ℝ) (i : Fin (N+1)) : ℝ :=
  (N.choose i.val:ℝ) * t^i.val * (1-t)^(N-i.val)

private theorem unitMoment (N : ℕ) (t : ℝ) (a : ℕ) (ha : a ≤ N) :
    ∑ i : Fin (N+1), basis N t i * ((i.val.choose a:ℝ) / N.choose a) = t^a := by
  let g (i : ℕ) := (N.choose i:ℝ) * t^i * (1-t)^(N-i) * ((i.choose a:ℝ) / N.choose a)
  change ∑ i : Fin (N+1), g i = _
  rw [Fin.sum_univ_eq_sum_range]
  rw [show N+1=a+(N-a+1) by omega,sum_range_add]
  have low : ∑ i ∈ range a, g i = 0 := by
    apply sum_eq_zero
    intro i hi
    simp [g,Nat.choose_eq_zero_of_lt (mem_range.mp hi)]
  rw [low,zero_add]
  have notzero : (N.choose a:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos ha).ne'
  have term (i : ℕ) (hi : i ∈ range (N-a+1)) :
      g (a+i) = t^a * ((t^i * (1-t)^(N-a-i)) * ((N-a).choose i:ℝ)) := by
    have hin := mem_range.mp hi
    have h : (N.choose (a+i):ℝ) * ( (a+i).choose a:ℝ) = (N.choose a:ℝ) * ((N-a).choose i:ℝ) := by
      exact_mod_cast (show N.choose (a+i) * (a+i).choose a = N.choose a * (N-a).choose i by
        simpa using Nat.choose_mul (n:=N) (k:=a+i) (s:=a) (by omega) (by omega))
    unfold g
    rw [pow_add,show N-(a+i)=N-a-i by omega]
    field_simp
    linear_combination t^a * t^i * (1-t)^(N-a-i) * h
  rw [sum_congr rfl term,←mul_sum,←add_pow]
  simp

theorem total (N : ℕ) (t : ℝ) : ∑ i, basis N t i = 1 := by
  simpa using unitMoment N t 0 (by omega)

theorem nonneg {N : ℕ} {t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1) (i : Fin (N+1)) : 0 ≤ basis N t i := by
  have ht' : 0 ≤ 1-t := by linarith [ht.2]
  have := ht.1
  unfold basis
  positivity

theorem recover (N : ℕ) (lo hi : ℚ) (t : ℝ) (a : ℕ) (ha : a ≤ N) :
    ∑ i, basis N t i * (powerControl N lo hi i a:ℝ) = ((lo:ℝ)+t*((hi:ℝ)-lo))^a := by
  unfold powerControl
  push_cast
  simp_rw [mul_sum]
  rw [sum_comm,show (lo:ℝ)+t*((hi:ℝ)-lo)=t*((hi:ℝ)-lo)+(lo:ℝ) by ring,add_pow]
  apply sum_congr rfl
  intro h hh
  have hh' : h ≤ N := by have := mem_range.mp hh; omega
  calc
    _ = ((a.choose h:ℝ) * (lo:ℝ)^(a-h) * ((hi:ℝ)-lo)^h) *
        ∑ i, basis N t i * ((i.val.choose h:ℝ)/(N.choose h:ℝ)) := by
      rw [mul_sum]; apply sum_congr rfl; intros; ring
    _ = _ := by rw [unitMoment _ _ _ hh',mul_pow]; ring

theorem mix_interval {lo hi : ℚ} {x : ℝ} (hx : (lo:ℝ) ≤ x ∧ x ≤ hi) :
    ∃ t : ℝ, (0 ≤ t ∧ t ≤ 1) ∧ (lo:ℝ)+t*((hi:ℝ)-lo) = x := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with eq | lt
  · exact ⟨0,⟨le_rfl,zero_le_one⟩,by linarith [hx.1,hx.2]⟩
  · have pos : 0 < (hi:ℝ)-lo := sub_pos.mpr lt
    refine ⟨(x-lo)/((hi:ℝ)-lo),⟨div_nonneg (sub_nonneg.mpr hx.1) pos.le,
      (div_le_one pos).mpr (by linarith [hx.2])⟩,?_⟩
    rw [div_mul_cancel₀ _ pos.ne']; ring


abbrev DrawIndex := Fin 4 → Fin 11

noncomputable def weight (t : Fin 4 → ℝ) (q : DrawIndex) : ℝ :=
  ∏ i, basis 10 (t i) (q i)

/-- The exact symmetrized fourth-order control. Each draw may range over a
different closed subinterval after splitting the original support. -/
def symControl (lo hi : Fin 4 → ℚ) (q : DrawIndex) (v : Fin 4 → ℕ) : ℚ :=
  (1/24:ℚ) * ∑ σ : Equiv.Perm (Fin 4), ∏ i, powerControl 10 (lo i) (hi i) (q i) (v (σ i))

theorem weight_total (t : Fin 4 → ℝ) : ∑ q, weight t q = 1 := by
  unfold weight
  rw [←Fintype.prod_sum]
  simp only [total,prod_const_one]

theorem weight_nonneg {t : Fin 4 → ℝ} (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1) (q : DrawIndex) :
    0 ≤ weight t q := prod_nonneg fun i _ => nonneg (ht i) (q i)

theorem sym_recover (lo hi : Fin 4 → ℚ) (t : Fin 4 → ℝ) (v : Fin 4 → ℕ)
    (hv : ∀ i, v i ≤ 10) :
    ∑ q, weight t q * (symControl lo hi q v:ℝ) =
      symPower4 v (fun i => (lo i:ℝ)+t i*((hi i:ℝ)-lo i)) := by
  have moment (σ : Equiv.Perm (Fin 4)) :
      (∑ q, weight t q * ∏ i, (powerControl 10 (lo i) (hi i) (q i) (v (σ i)):ℝ)) =
        ∏ i, ((lo i:ℝ)+t i*((hi i:ℝ)-lo i))^v (σ i) := by
    unfold weight
    simp_rw [←prod_mul_distrib]
    rw [←Fintype.prod_sum (fun (i : Fin 4) (j : Fin 11) => basis 10 (t i) j * (powerControl 10 (lo i) (hi i) j (v (σ i)):ℝ))]
    exact prod_congr rfl fun i _ => recover 10 (lo i) (hi i) (t i) (v (σ i)) (hv _)
  unfold symControl symPower4
  push_cast
  simp only [Pi.smul_apply,smul_eq_mul,sum_apply]
  simp_rw [←mul_assoc, mul_comm (weight t _) (1/24:ℝ),mul_assoc,mul_sum]
  rw [sum_comm]
  simp_rw [←mul_sum,moment]

end MMSFormal.MomentTwelve.Bernstein
