import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedModel

namespace MMSFormal.MomentTwelve.Fixed
open Finset Bernstein

def ControlsBounded (ts : List Atom) : Prop :=
  ∀ e ∈ ts, e.head ≤ 12 ∧ ∀ i : Fin 4, e.draws.getD i 0 ≤ 10

private theorem shape_bounds (xs : List ℕ) (d : ℕ) (ha : ∀ a ∈ xs, 2 ≤ a)
    (hd : xs.sum = d) (h12 : d ≤ 12) :
    2*xs.length ≤ d ∧ ∀ i : Fin 4, (TwoMark.Archive.drawPowers xs).getD i 0 ≤ 10 := by
  have size (ys : List ℕ) (h : ∀ a ∈ ys, 2 ≤ a) : 2*ys.length ≤ ys.sum := by
    induction ys with
    | nil => simp
    | cons a ys ih =>
      have h₀ := h a List.mem_cons_self
      have h₁ := ih fun b hb => h b (List.mem_cons_of_mem a hb)
      simp only [List.length_cons,List.sum_cons]
      omega
  refine ⟨hd ▸ size xs ha,?_⟩
  intro i
  let powers := TwoMark.Archive.drawPowers xs
  by_cases hi : i.val < powers.length
  · change powers.getD i.val 0 ≤ 10
    rw [List.getD_eq_getElem _ _ hi]
    have hm := List.getElem_mem (l:=powers) hi
    obtain ⟨a,hw,eq⟩ := List.mem_map.mp hm
    obtain ⟨hin,_⟩ := List.mem_filter.mp hw
    have hh : a ≤ xs.sum := List.le_sum_of_mem hin
    change a-2 = _ at eq
    omega
  · change powers.getD i.val 0 ≤ 10
    rw [List.getD_eq_default _ _ (by omega)]
    decide

theorem branch_bounded (m s : ℕ) (cs : List ℤ) (slope Q delta : ℚ) (degree : cs.length ≤ 13) :
    ControlsBounded (branchTerms m s cs slope Q delta) := by
  intro t ht
  obtain ⟨l,hl,he⟩ := List.mem_flatMap.mp ht
  obtain ⟨e,he,hr⟩ := List.mem_flatMap.mp he
  obtain ⟨r,hr,hm⟩ := List.mem_flatMap.mp hr
  rw [List.mem_range] at hl hr
  have hl' : l ≤ 12 := by omega
  obtain ⟨small,esum⟩ := shape_valid hl' he
  obtain ⟨length,draws⟩ := shape_bounds e.1 l small esum hl'
  unfold atomBlock at hm
  split at hm
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    rw [List.mem_range] at hj
    exact ⟨by dsimp; omega,draws⟩
  · contradiction

def control (ts : List Atom) (a b : ℚ) (i : Fin 13) (lo hi : Fin 4 → ℚ)
    (q : DrawIndex) : ℚ :=
  (ts.map fun e => e.coeff * powerControl 12 a b i e.head *
    symControl lo hi q (fun j => e.draws.getD j 0)).sum

private theorem atom_mix (e : Atom) (a b : ℚ) (lo hi : Fin 4 → ℚ) (s : ℝ) (t : Fin 4 → ℝ)
    (he : e.head ≤ 12 ∧ ∀ i : Fin 4, e.draws.getD i 0 ≤ 10) :
    (∑ i, basis 12 s i * ∑ q, weight t q *
      ((e.coeff:ℝ) * (powerControl 12 a b i e.head:ℝ) *
        (symControl lo hi q (fun j => e.draws.getD j 0):ℝ))) =
      (e.coeff:ℝ) * ((a:ℝ)+s*((b:ℝ)-a))^e.head *
        sym (fun j => (lo j:ℝ)+t j*((hi j:ℝ)-lo j)) e.draws := by
  have inner (i : Fin 13) :
      (∑ q, weight t q * ((e.coeff:ℝ) * (powerControl 12 a b i e.head:ℝ) *
        (symControl lo hi q (fun j => e.draws.getD j 0):ℝ))) =
      (e.coeff:ℝ) * (powerControl 12 a b i e.head:ℝ) *
        sym (fun j => (lo j:ℝ)+t j*((hi j:ℝ)-lo j)) e.draws := by
    rw [sym,←sym_recover lo hi t _ he.2,mul_sum]
    exact sum_congr rfl fun q _ => by ring
  simp_rw [inner]
  rw [←recover 12 a b s e.head he.1,mul_sum,sum_mul]
  exact sum_congr rfl fun i _ => by ring

theorem control_recover (ts : List Atom) (a b : ℚ) (lo hi : Fin 4 → ℚ) (s : ℝ)
    (t : Fin 4 → ℝ) (valid : ControlsBounded ts) :
    ∑ i, basis 12 s i * ∑ q, weight t q * (control ts a b i lo hi q:ℝ) =
      evalTerms ts ((a:ℝ)+s*((b:ℝ)-a)) (sym fun j => (lo j:ℝ)+t j*((hi j:ℝ)-lo j)) := by
  induction ts with
  | nil => simp [control,evalTerms]
  | cons e ts ih =>
    have h := ih fun u hu => valid u (List.mem_cons_of_mem e hu)
    have hcons (i q) : control (e::ts) a b i lo hi q =
        e.coeff * powerControl 12 a b i e.head * symControl lo hi q (fun j => e.draws.getD j 0) +
        control ts a b i lo hi q := rfl
    simp only [hcons,Rat.cast_add,Rat.cast_mul,mul_add,sum_add_distrib]
    rw [atom_mix e a b lo hi s t (valid _ List.mem_cons_self),h]
    rfl

theorem score_of_controls (ts : List Atom) (a b : ℚ) (lo hi : Fin 4 → ℚ) (target : ℚ)
    (valid : ControlsBounded ts) (pass : ∀ i q, target ≤ control ts a b i lo hi q)
    (x : ℝ) (z : Fin 4 → ℝ) (hx : (a:ℝ) ≤ x ∧ x ≤ b)
    (hz : ∀ i, (lo i:ℝ) ≤ z i ∧ z i ≤ hi i) : (target:ℝ) ≤ evalTerms ts x (sym z) := by
  obtain ⟨s,hs,hx'⟩ := mix_interval hx
  choose t ht he using fun i => mix_interval (hz i)
  have he' : (fun j => (lo j:ℝ)+t j*((hi j:ℝ)-lo j)) = z := funext he
  rw [←hx',←he',←control_recover ts a b lo hi s t valid]
  have eq : (∑ i, basis 12 s i * ∑ q, weight t q * (target:ℝ)) = target := by
    simp only [←sum_mul,weight_total,total,one_mul]
  rw [←eq]
  apply sum_le_sum
  intro i hi'
  apply mul_le_mul_of_nonneg_left _ (nonneg hs i)
  apply sum_le_sum
  intro q hq
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast pass i q) (weight_nonneg ht q)

end MMSFormal.MomentTwelve.Fixed
