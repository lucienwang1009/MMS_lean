import MMSFormal.Part02MainResults.Propagation
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace MMS
open Finset Sampling

private theorem shuffle_average {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Finset ι) (f : Finset ι → ℝ) :
    (∑ σ : Equiv.Perm ι, f (A.map σ.toEmbedding)) / Fintype.card (Equiv.Perm ι) =
      average univ A.card f := by
  classical
  let S := (univ : Finset ι).powersetCard A.card
  let U (B : Finset ι) := ∑ σ : Equiv.Perm ι, f (B.map σ.toEmbedding)
  have equal {B : Finset ι} (hB : B ∈ S) : U A = U B := by
    have hc := (mem_powersetCard.mp hB).2
    let e : A ≃ B := A.equivOfCardEq hc.symm
    let τ : Equiv.Perm ι := e.extendSubtype
    have mapA : A.map τ.toEmbedding = B := by
      apply eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
        exact e.extendSubtype_mem y hy
      · simpa using hc.le
    let right : Equiv.Perm ι ≃ Equiv.Perm ι :=
      ⟨fun σ => τ.trans σ, fun σ => τ.symm.trans σ,
        fun σ => by ext x; simp, fun σ => by ext x; simp⟩
    unfold U
    rw [←mapA]
    simp only [map_map]
    exact (Equiv.sum_comp right (fun σ : Equiv.Perm ι => f (A.map σ.toEmbedding))).symm
  have permute (σ : Equiv.Perm ι) : ∑ B ∈ S, f (B.map σ.toEmbedding) = ∑ B ∈ S, f B := by
    have h := powersetCard_map σ.toEmbedding A.card (univ : Finset ι)
    rw [map_univ_equiv] at h
    change _ = ∑ B ∈ univ.powersetCard A.card, f B
    conv_rhs => rw [h]
    simp only [S,sum_map,RelEmbedding.coe_toEmbedding,mapEmbedding_apply]
  have key : (S.card:ℝ)*U A = (Fintype.card (Equiv.Perm ι):ℝ)*(∑ B ∈ S, f B) := by
    calc
      _ = ∑ _B ∈ S, U A := by simp
      _ = ∑ B ∈ S, U B := sum_congr rfl fun B hB => equal hB
      _ = ∑ σ : Equiv.Perm ι, ∑ B ∈ S, f (B.map σ.toEmbedding) := sum_comm
      _ = _ := by simp_rw [permute]; simp
  have pc : (0:ℝ) < Fintype.card (Equiv.Perm ι) := by exact_mod_cast Fintype.card_pos
  have nc : 0 < S.card := card_pos.mpr ⟨A,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  have cardS : S.card = (univ : Finset ι).card.choose A.card := card_powersetCard ..
  unfold average
  rw [←cardS]
  exact (div_eq_div_iff pc.ne' (by exact_mod_cast nc.ne')).mpr (by simpa [U,mul_comm] using key)

/-- Equal packets lift a counting theorem at (m,s) to its multiple (md,sd).
Averaging over permutations makes each fixed packet union uniform on the sd-slice. -/
private theorem star_packets_fin {m s d : ℕ}
    (hs : 0 < s) (hsm : s ≤ m) (hd : 0 < d) (H : Star (Fin m) m s)
    (x : Fin (m*d) → ℝ) (hx : 0 ≤ ∑ i, x i) :
    (m*d-1).choose (s*d-1) ≤ (good univ (s*d) x).card := by
  classical
  let N := m*d
  let K := s*d
  let E : Fin m × Fin d ≃ Fin N := finProdFinEquiv
  let block (T : Finset (Fin m)) := (T ×ˢ (univ : Finset (Fin d))).map E.toEmbedding
  let win (I : Finset (Fin N)) : ℝ := if 0 ≤ ∑ i ∈ I, x i then 1 else 0
  let g (σ : Equiv.Perm (Fin N)) (T : Finset (Fin m)) := win ((block T).map σ.toEmbedding)
  have cb (T : Finset (Fin m)) (hT : T ∈ univ.powersetCard s) : (block T).card = K := by
    simp [block,K,card_product,(mem_powersetCard.mp hT).2]
  have cond (σ : Equiv.Perm (Fin N)) : (s:ℝ)/m ≤ average univ s (g σ) := by
    let w (a : Fin m) := ∑ b : Fin d, x (σ (E (a,b)))
    have total : 0 ≤ ∑ a, w a := by
      rw [show (∑ a, w a) = ∑ ab : Fin m × Fin d, x ((E.trans σ) ab) from
        (Fintype.sum_prod_type (fun ab : Fin m × Fin d => x ((E.trans σ) ab))).symm, Equiv.sum_comp]
      exact hx
    have rate := (star_iff_probability univ w hs (by simpa using hsm)).mp
      (by simpa using H univ (by simp) w total)
    rw [success_eq_average] at rate
    have term (T : Finset (Fin m)) : (∑ a ∈ T, w a) = ∑ i ∈ (block T).map σ.toEmbedding, x i := by
      simp [block,w,sum_product]
    simpa only [card_univ,Fintype.card_fin,g,win,← term] using rate
  let ns : ℝ := Fintype.card (Equiv.Perm (Fin N))
  have npos : 0 < ns := by dsimp [ns]; exact_mod_cast Fintype.card_pos
  have mix : (s:ℝ)/m ≤ (∑ σ, average univ s (g σ))/ns := by
    apply (le_div_iff₀ npos).mpr
    have h := sum_le_sum (fun σ (_ : σ ∈ univ) => cond σ)
    simpa [ns,mul_comm] using h
  have exch : (∑ σ, average univ s (g σ))/ns =
      average univ s (fun T => (∑ σ, g σ T)/ns) := by
    unfold average
    rw [←sum_div, sum_comm, ←sum_div]
    ring
  have fixed (T : Finset (Fin m)) (hT : T ∈ univ.powersetCard s) :
      (∑ σ, g σ T)/ns = average univ K win := by
    simpa only [cb T hT] using shuffle_average (block T) win
  have totalRate : (s:ℝ)/m ≤ average univ K win := by
    rw [exch] at mix
    apply mix.trans
    rw [← average_const (univ : Finset (Fin m)) s (by simpa using hsm) (average univ K win)]
    exact average_mono fun T hT => (fixed T hT).le
  have con := star_iff_probability univ x (Nat.mul_pos hs hd) (by simpa using Nat.mul_le_mul_right d hsm)
  simp only [card_univ,Fintype.card_fin] at con
  apply con.mpr
  rw [success_eq_average]
  have hd' : (d:ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simpa [win,N,K,Nat.cast_mul,mul_div_mul_right _ _ hd'] using totalRate

/-- Restrict a counting theorem to populations carried by an embedding of labels. -/
private theorem star_comap {α β : Type*} [DecidableEq α] [DecidableEq β]
    {m s : ℕ} (e : β ↪ α) (H : Star α m s) : Star β m s := by
  classical
  intro pop size x total
  let y := Function.extend e x (fun _ => 0)
  have val (i) : y (e i) = x i := e.injective.extend_apply _ _ i
  have result := H (pop.map e) (by simpa using size) y (by simpa [val] using total)
  have eq : good (pop.map e) s y = (good pop s x).map (mapEmbedding e).toEmbedding := by
    unfold good
    rw [powersetCard_map,filter_map]
    apply congrArg (map (mapEmbedding e).toEmbedding)
    apply filter_congr
    intro I _
    change (0 ≤ ∑ i ∈ I.map e, y i) ↔ 0 ≤ ∑ i ∈ I, x i
    simp [val]
  simpa [eq] using result

/-- For a fixed ambient label type, the smaller packet population can be realized
on the same labels whenever a population of the larger size occurs. -/
theorem star_packets {α : Type*} [DecidableEq α] {m s d : ℕ}
    (hs : 0 < s) (hsm : s ≤ m) (hd : 0 < d) (H : Star α m s) : Star α (m*d) (s*d) := by
  intro pop size x total
  let enum := (pop.equivFinOfCardEq size).symm
  let embed : Fin m ↪ α := ((Fin.castLEEmb (Nat.le_mul_of_pos_right m hd)).trans
    enum.toEmbedding).trans ⟨Subtype.val,Subtype.val_injective⟩
  let e : Fin (m*d) ↪ α := enum.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have allLabels : univ.map e = pop := by
    ext a
    constructor
    · intro ha
      obtain ⟨i, _, rfl⟩ := mem_map.mp ha
      exact (enum i).property
    · intro ha
      obtain ⟨i, hi⟩ := enum.surjective ⟨a,ha⟩
      exact mem_map.mpr ⟨i, mem_univ _, congrArg Subtype.val hi⟩
  have totalFin : 0 ≤ ∑ i, x (e i) := by rw [← sum_map,allLabels]; exact total
  apply (star_packets_fin hs hsm hd (star_comap embed H) (fun i => x (e i)) totalFin).trans
  apply card_le_card_of_injOn (fun I => I.map e)
  · intro I hI
    obtain ⟨⟨_,hc⟩,hp⟩ := mem_good.mp hI
    exact mem_good.mpr ⟨⟨allLabels ▸ map_subset_map.mpr (subset_univ I),by simpa using hc⟩,by simpa using hp⟩
  · exact (Finset.map_injective e).injOn

end MMS
