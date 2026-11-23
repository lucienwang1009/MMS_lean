import MMSFormal.Part05StartingInterval.NegativePartitions.NegativeExtremizer
import MMSFormal.Part02MainResults.Grouping

namespace MMSFormal.Edition24
open Finset MMS MMS.Sampling

variable {α : Type*} [DecidableEq α]

/-- A bound for populations of nonnegative total applies after deleting any marked negative. -/
theorem negative_deletion (s A : Finset α) (hA : A ⊆ s) (k b : ℕ)
    (hk : k < s.card) (hb : b < A.card) (x : α → ℝ) (L : ℝ)
    (total : 0 ≤ ∑ i ∈ s, x i) (neg : ∀ i ∈ A, x i < 0)
    (H : ∀ t : Finset α, t.card = s.card-1 → 0 ≤ ∑ j ∈ t, x j → L ≤ success t k x) :
    ((A.card:ℝ) * ((s.card:ℝ)-k) * L / s.card -
        ∑ j ∈ range b, ((b:ℝ) - j) * layerMass s.card A.card k j) /
        ((A.card:ℝ)-b) ≤ success s k x := by
  apply marked_deletion s A hA k b hk hb x L
  intro i hi
  apply H _ (card_erase_of_mem (hA hi))
  linarith [sum_erase_add s x (hA hi), neg i hi]

open private shuffle_average from MMSFormal.Part02MainResults.Grouping in
private theorem packet_rate_fin {m t d : ℕ} (hsm : t ≤ m) (L : ℝ)
    (H : ∀ w : Fin m → ℝ, 0 ≤ ∑ i, w i → L ≤ success univ t w)
    (x : Fin (m*d) → ℝ) (hx : 0 ≤ ∑ i, x i) : L ≤ success univ (t*d) x := by
  classical
  let N := m*d
  let K := t*d
  let E : Fin m × Fin d ≃ Fin N := finProdFinEquiv
  let block (T : Finset (Fin m)) := (T ×ˢ (univ : Finset (Fin d))).map E.toEmbedding
  let win (I : Finset (Fin N)) : ℝ := if 0 ≤ ∑ i ∈ I, x i then 1 else 0
  let g (σ : Equiv.Perm (Fin N)) (T : Finset (Fin m)) := win ((block T).map σ.toEmbedding)
  have cb (T : Finset (Fin m)) (hT : T ∈ univ.powersetCard t) : (block T).card = K := by
    simp [block,K,card_product,(mem_powersetCard.mp hT).2]
  have cond (σ : Equiv.Perm (Fin N)) : L ≤ average univ t (g σ) := by
    let w (a : Fin m) := ∑ b : Fin d, x (σ (E (a,b)))
    have total : 0 ≤ ∑ a, w a := by
      rw [show (∑ a, w a) = ∑ ab : Fin m × Fin d, x ((E.trans σ) ab) from
        (Fintype.sum_prod_type (fun ab : Fin m × Fin d => x ((E.trans σ) ab))).symm, Equiv.sum_comp]
      exact hx
    have rate := H w total
    rw [success_eq_average] at rate
    have term (T : Finset (Fin m)) : (∑ a ∈ T, w a) = ∑ i ∈ (block T).map σ.toEmbedding, x i := by
      simp [block,w,sum_product]
    simpa only [g,win,←term] using rate
  let ns : ℝ := Fintype.card (Equiv.Perm (Fin N))
  have npos : 0 < ns := by dsimp [ns]; exact_mod_cast Fintype.card_pos
  have mix : L ≤ (∑ σ, average univ t (g σ))/ns := by
    apply (le_div_iff₀ npos).mpr
    have h := sum_le_sum (fun σ (_ : σ ∈ univ) => cond σ)
    simpa [ns,mul_comm] using h
  have exch : (∑ σ, average univ t (g σ))/ns =
      average univ t (fun T => (∑ σ, g σ T)/ns) := by
    unfold average
    rw [←sum_div, sum_comm, ←sum_div]
    ring
  have fixed (T : Finset (Fin m)) (hT : T ∈ univ.powersetCard t) :
      (∑ σ, g σ T)/ns = average univ K win := by
    simpa only [cb T hT] using shuffle_average (block T) win
  rw [success_eq_average]
  rw [exch] at mix
  apply mix.trans
  change average univ t _ ≤ average univ K win
  rw [← average_const (univ : Finset (Fin m)) t (by simpa using hsm) (average univ K win)]
  exact average_mono fun T hT => (fixed T hT).le

/-- Averaging over equal packets preserves an arbitrary lower bound on the
winning probability, including bounds different from the star density. -/
theorem packet_rate {m t d : ℕ} (hsm : t ≤ m) (L : ℝ)
    (H : ∀ w : Fin m → ℝ, 0 ≤ ∑ i, w i → L ≤ success univ t w)
    (s : Finset α) (hs : s.card = m*d) (x : α → ℝ) (hx : 0 ≤ ∑ i ∈ s, x i) :
    L ≤ success s (t*d) x := by
  classical
  let e := (s.equivFinOfCardEq hs).symm
  let emb : Fin (m*d) ↪ α := e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have rng : univ.map emb = s := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,-,rfl⟩ := mem_map.mp hi
      exact (e j).property
    · intro hi
      obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
      exact mem_map.mpr ⟨j,mem_univ _,congrArg Subtype.val hj⟩
  have total : 0 ≤ ∑ i, x (emb i) := by rw [←sum_map,rng]; exact hx
  have rate := packet_rate_fin (d:=d) hsm L H (fun i => x (emb i)) total
  rw [success_eq_average,average,←rng,powersetCard_map, sum_map]
  simpa only [success_eq_average,average,RelEmbedding.coe_toEmbedding,mapEmbedding_apply,
    sum_map,card_map] using rate

end MMSFormal.Edition24
