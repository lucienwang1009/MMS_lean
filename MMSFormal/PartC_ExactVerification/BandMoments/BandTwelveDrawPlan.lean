import MMSFormal.PartC_ExactVerification.BandMoments.BandTwelveIndices

namespace MMSFormal.MomentTwelve.Band
open Finset Bernstein

abbrev Quad (α : Type) := α × α × α × α

def slots : List (Quad (Fin 4)) :=
  [(0,1,2,3), (0,1,3,2), (0,2,1,3), (0,2,3,1), (0,3,1,2), (0,3,2,1), (1,0,2,3), (1,0,3,2), (1,2,0,3), (1,2,3,0), (1,3,0,2), (1,3,2,0), (2,0,1,3), (2,0,3,1), (2,1,0,3), (2,1,3,0), (2,3,0,1), (2,3,1,0), (3,0,1,2), (3,0,2,1), (3,1,0,2), (3,1,2,0), (3,2,0,1), (3,2,1,0)]

private def encode (σ : Equiv.Perm (Fin 4)) : Quad (Fin 4) := (σ 0,σ 1,σ 2,σ 3)

private theorem encode_inj : Function.Injective encode := by
  intro σ τ he
  simp only [encode,Prod.mk.injEq] at he
  apply Equiv.ext
  intro i
  fin_cases i
  · exact he.1
  · exact he.2.1
  · exact he.2.2.1
  · exact he.2.2.2

private theorem perm_sum (f : Quad (Fin 4) → ℤ) :
    (∑ σ : Equiv.Perm (Fin 4), f (encode σ)) = (slots.map f).sum := by
  have seteq : univ.image encode = slots.toFinset := by decide +kernel
  rw [←sum_image (f:=f) (g:=encode) (fun a _ b _ h => encode_inj h),seteq]
  exact List.sum_toFinset _ (show slots.Nodup by decide)

def permTerms (v : Fin 4 → ℕ) : List (Quad ℕ) :=
  slots.map (fun (a,b,c,d) => (v a,v b,v c,v d))

def quadValue (g : DrawGrid) (q : DrawIndex) (a : Quad ℕ) : ℤ :=
  g.entry (q 0) a.1 * g.entry (q 1) a.2.1 * g.entry (q 2) a.2.2.1 * g.entry (q 3) a.2.2.2

theorem sym_slots (g : DrawGrid) (q : DrawIndex) (v : Fin 4 → ℕ) :
    g.sym q v = ((permTerms v).map (quadValue g q)).sum := by
  unfold DrawGrid.sym
  simp only [Fin.prod_univ_four]
  convert perm_sum (fun a => g.entry (q 0) (v a.1) * g.entry (q 1) (v a.2.1) *
      g.entry (q 2) (v a.2.2.1) * g.entry (q 3) (v a.2.2.2)) using 1

/-- Collect the equal products caused by repetitions in the exponent tuple. -/
def addTerm (a : Quad ℕ) : List (Quad ℕ × ℤ) → List (Quad ℕ × ℤ)
  | [] => [(a,1)]
  | (b,m)::t => if a=b then (b,m+1)::t else (b,m)::addTerm a t

def collect : List (Quad ℕ) → List (Quad ℕ × ℤ)
  | [] => []
  | a::as => addTerm a (collect as)

private theorem collect_sound (f : Quad ℕ → ℤ) (l : List (Quad ℕ)) :
    ((collect l).map (fun e => e.2*f e.1)).sum = (l.map f).sum := by
  have ins (a : Quad ℕ) (ds : List (Quad ℕ × ℤ)) :
      ((addTerm a ds).map (fun e => e.2*f e.1)).sum = f a + (ds.map (fun e => e.2*f e.1)).sum := by
    induction ds with
    | nil => simp [addTerm]
    | cons t ts ih =>
      obtain ⟨b,w⟩ := t
      by_cases h : a=b
      · subst b; simp [addTerm,add_mul]; ring
      · simp [addTerm,h,ih]; ring
  induction l with
  | nil => rfl
  | cons a l ih => simp [collect,ins,ih]

def plan (v : Fin 4 → ℕ) := collect (permTerms v)

def applyPlan (g : DrawGrid) (q : DrawIndex) (s : List (Quad ℕ × ℤ)) :=
  (s.map (fun e => e.2 * quadValue g q e.1)).sum

theorem apply_plan (g : DrawGrid) (q : DrawIndex) (v : Fin 4 → ℕ) :
    applyPlan g q (plan v) = g.sym q v := by
  rw [sym_slots]
  exact collect_sound _ _

end MMSFormal.MomentTwelve.Band
