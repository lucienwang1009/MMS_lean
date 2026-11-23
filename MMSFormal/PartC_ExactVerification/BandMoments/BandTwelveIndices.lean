import MMSFormal.PartC_ExactVerification.BandMoments.BandTwelveControl
import Mathlib.Data.Fin.Tuple.Sort

namespace MMSFormal.MomentTwelve.Band
open Finset Bernstein OneMark.Continuous

theorem DrawGrid.sym_perm (g : DrawGrid) (q : DrawIndex) (σ : Equiv.Perm (Fin 4)) (v : Fin 4 → ℕ) :
    g.sym (q ∘ σ) v = g.sym q v := by
  let f (τ : Equiv.Perm (Fin 4)) := ∏ i, g.entry (q i) (v (τ i))
  change (∑ τ : Equiv.Perm (Fin 4), ∏ i, g.entry (q (σ i)) (v (τ i))) = ∑ τ, f τ
  calc
    _ = ∑ τ : Equiv.Perm (Fin 4), f (τ * σ⁻¹) := by
      apply sum_congr rfl
      intro τ _
      have he := Equiv.prod_comp σ (fun i => g.entry (q i) (v ((τ*σ⁻¹) i)))
      simpa [f,Equiv.Perm.mul_apply] using he
    _ = _ := Equiv.sum_comp (Equiv.mulRight σ⁻¹) f

private theorem integerWeights_perm (g : DrawGrid) (q : DrawIndex) (σ : Equiv.Perm (Fin 4))
    (ts : List BasisTerm) : integerWeights g (q ∘ σ) ts = integerWeights g q ts := by
  unfold integerWeights
  apply List.map_congr_left
  rintro ⟨_ | sh,e⟩ _
  · rfl
  · exact g.sym_perm q σ _

/-- The symmetric four-draw grid has 1001 ordered indices at degree ten. -/
def group (r : Archive.BandRow) (a : Fin 11) : Bool :=
  let ts := zeroChart r
  let prepared := Linear.prepare zeroBounds (ts.map Prod.snd)
  let g := drawGrid r.lo r.hi
  let ids := List.finRange 11
  ids.all fun b => b < a || ids.all (fun c => c < b || ids.all (fun d =>
    d < c || Linear.check prepared (integerWeights g ![a,b,c,d] ts)))

theorem groups_sound (r : Archive.BandRow) (passed : ∀ a, group r a = true) (q : DrawIndex) :
    checkZero r q = true := by
  let σ := Tuple.sort q
  let q' := q ∘ σ
  have hm : Monotone q' := Tuple.monotone_sort q
  have hb := List.all_eq_true.mp (passed (q' 0)) (q' 1) (List.mem_finRange _)
  have bc := List.all_eq_true.mp (Bool.or_eq_true_iff.mp hb |>.resolve_left
    (by simpa using not_lt_of_ge (hm (show (0:Fin 4) ≤ 1 by decide)))) (q' 2) (List.mem_finRange _)
  have cd := List.all_eq_true.mp (Bool.or_eq_true_iff.mp bc |>.resolve_left
    (by simpa using not_lt_of_ge (hm (show (1:Fin 4) ≤ 2 by decide)))) (q' 3) (List.mem_finRange _)
  have ok := (Bool.or_eq_true_iff.mp cd).resolve_left
    (by simpa using not_lt_of_ge (hm (show (2:Fin 4) ≤ 3 by decide)))
  have eq : ![q' 0,q' 1,q' 2,q' 3] = q' := by funext i; fin_cases i <;> rfl
  rw [eq] at ok
  change Linear.check (Linear.prepare zeroBounds ((zeroChart r).map Prod.snd))
    (integerWeights (drawGrid r.lo r.hi) q (zeroChart r)) = true
  rw [←integerWeights_perm (drawGrid r.lo r.hi) q σ]
  exact ok

end MMSFormal.MomentTwelve.Band
