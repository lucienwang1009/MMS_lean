import MMSFormal.PartC_ExactVerification.MomentIdentities.MomentEightShapes
import Mathlib.Data.List.Sort

namespace MMSFormal.MomentEight
open Finset MMS.Sampling
open private ordered average_ordered inclusion erase_powerSum from MMSFormal.Part03Sampling.FiniteSampling

private abbrev Terms (β : Type) := List (β × ℤ)

private def eval {β : Type} (f : β → ℝ) (es : Terms β) : ℝ :=
  (es.map fun e => (e.2:ℝ)*f e.1).sum

/-- The operations below only manipulate integer coefficients. -/
private def insertTerm {β : Type} [DecidableEq β] (a : β) (v : ℤ) : Terms β → Terms β
  | [] => [(a,v)]
  | (b,w)::es => if a=b then (a,v+w)::es else (b,w)::insertTerm a v es

private def collect {β : Type} [DecidableEq β] (es : Terms β) : Terms β :=
  es.foldr (fun e => insertTerm e.1 e.2) []

private theorem eval_insert {β : Type} [DecidableEq β] (f : β → ℝ) (a : β) (v : ℤ)
    (es : Terms β) : eval f (insertTerm a v es) = (v:ℝ)*f a + eval f es := by
  induction es with
  | nil => simp [eval,insertTerm]
  | cons e es ih =>
    rcases e with ⟨b,w⟩
    by_cases h : a=b
    · subst b; simp [insertTerm,eval, add_mul]; ring
    · simp only [insertTerm,if_neg h,eval,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]; ring

private theorem eval_collect {β : Type} [DecidableEq β] (f : β → ℝ) (es : Terms β) :
    eval f (collect es) = eval f es := by
  induction es with
  | nil => rfl
  | cons e es ih => change eval f (insertTerm e.1 e.2 (collect es)) = _; rw [eval_insert,ih]; rfl

private def scaleTerms {β : Type} (c : ℤ) (es : Terms β) : Terms β :=
  es.map fun e => (e.1,c*e.2)

private theorem eval_scale {β : Type} (f : β → ℝ) (c : ℤ) (es : Terms β) :
    eval f (scaleTerms c es) = (c:ℝ)*eval f es := by
  simp only [eval,scaleTerms,List.map_map,Function.comp_def,Int.cast_mul,mul_assoc]
  exact List.sum_map_mul_left es _ (c:ℝ)

private def bindTerms {β γ : Type} (xs : Terms β) (f : β → Terms γ) : Terms γ :=
  xs.flatMap fun e => scaleTerms e.2 (f e.1)

private theorem eval_bind {β γ : Type} (g : γ → ℝ) (es : Terms β) (f : β → Terms γ) :
    eval g (bindTerms es f) = eval (fun e => eval g (f e)) es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change eval g (scaleTerms e.2 (f e.1) ++ bindTerms es f) = _
    rw [show ∀ a b, eval g (a++b) = eval g a + eval g b by intros; simp [eval],eval_scale,ih]; rfl

private def addLabel (a : ℕ) : List ℕ → List (List ℕ)
  | [] => [[a]]
  | b::bs => ((a+b)::bs)::(addLabel a bs).map (b::·)

variable {ι : Type*} [DecidableEq ι]

private noncomputable def orderVal (x : ι → ℝ) (s : Finset ι) (l : List ℕ) := ordered x l s

private theorem order_perm (x : ι → ℝ) {a b : List ℕ} (h : a.Perm b) (s : Finset ι) :
    orderVal x s a = orderVal x s b := by
  induction h generalizing s with
  | nil => rfl
  | cons _ _ ih => simp only [orderVal,ordered] at *; exact sum_congr rfl fun i _ => by rw [ih]
  | swap a b l =>
    simp only [orderVal,ordered,mul_sum]
    rw [sum_comm' (t':=s) (s':=s.erase) (by intro i j; simp [and_comm,and_left_comm,and_assoc,ne_comm])]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro i _
    have e : (s.erase i).erase j = (s.erase j).erase i := by ext u; simp [and_comm,and_left_comm]
    rw [e]; ring
  | trans _ _ ih₁ ih₂ => exact (ih₁ s).trans (ih₂ s)

private theorem sum_list (s : Finset ι) (l : List β) (f : β → ι → ℝ) :
    (l.map (fun a => ∑ i ∈ s, f a i)).sum =
      ∑ i ∈ s, (l.map (fun a => f a i)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih,sum_add_distrib]

private theorem addLabel_val (x : ι → ℝ) (s : Finset ι) (a : ℕ) (l : List ℕ) :
    ((addLabel a l).map (orderVal x s)).sum = powerSum x s a * orderVal x s l := by
  induction l generalizing s with
  | nil => simp [addLabel,orderVal,ordered,powerSum]
  | cons b bs ih =>
    change (∑ i ∈ s, x i^(a+b)*ordered x bs (s.erase i)) +
      (((addLabel a bs).map (b::·)).map (orderVal x s)).sum =
      powerSum x s a * ∑ i ∈ s, x i^b * ordered x bs (s.erase i)
    simp only [List.map_map,Function.comp_def,orderVal,ordered]
    rw [sum_list,←sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [List.sum_map_mul_left]
    change _ + x i^b * ((addLabel a bs).map (orderVal x (s.erase i))).sum = _
    rw [ih,erase_powerSum x s hi,pow_add]; dsimp only [orderVal]; ring

private def extend (a : ℕ) (l : List ℕ) : Terms (List ℕ) :=
  (addLabel a l).map fun sh => (sh.insertionSort (· ≤ ·),1)

private def expand : List ℕ → Terms (List ℕ)
  | [] => [([],1)]
  | a::as => collect (bindTerms (expand as) (extend a))

private theorem extend_val (x : ι → ℝ) (s : Finset ι) (a : ℕ) (l : List ℕ) :
    eval (orderVal x s) (extend a l) = powerSum x s a * orderVal x s l := by
  rw [←addLabel_val]
  unfold eval extend
  simp only [List.map_map,Function.comp_def,Int.cast_one,one_mul]
  congr 1
  exact List.map_congr_left fun sh _ => order_perm x (List.perm_insertionSort _ sh) s

private theorem expansion (x : ι → ℝ) (s : Finset ι) (l : List ℕ) :
    eval (orderVal x s) (expand l) = (l.map (powerSum x s)).prod := by
  induction l with
  | nil => simp [expand,eval,orderVal,ordered]
  | cons a l ih =>
    rw [expand,eval_collect,eval_bind]
    simp_rw [extend_val]
    simp only [List.map_cons,List.prod_cons,←ih,eval]
    convert (List.sum_map_mul_left (expand l) (fun e => (e.2:ℝ)*orderVal x s e.1) (powerSum x s a)) using 2
    apply List.map_congr_left; intros; ring

private abbrev Key := ℕ × List ℕ

private def lifted (j : ℕ) (l : List ℕ) : Terms Key :=
  (expand l).map fun e => ((j,e.1),e.2)

private def rawMoment (d : ℕ) : Terms Key :=
  (expand (List.replicate d 1)).map fun e => ((e.1.length,e.1),e.2)

private def tableMoment (d : ℕ) : Terms Key :=
  (momentTable d).flatMap fun e => bindTerms e.2 (fun j => lifted j e.1)

private def keyCode (k : Key) : ℕ := k.1*1000000000 + k.2.foldl (fun a b => 10*a+b) 0

private def canonical (ts : Terms Key) :=
  ((collect ts).filter (fun e => decide (e.2 ≠ 0))).insertionSort (fun a b => keyCode a.1 ≤ keyCode b.1)

private theorem canonical_eval (f : Key → ℝ) (ts : Terms Key) : eval f (canonical ts) = eval f ts := by
  have H (l : Terms Key) : eval f (l.filter (fun e => decide (e.2 ≠ 0))) = eval f l := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      by_cases h : e.2=0
      · simp [h,eval] at ih ⊢; exact ih
      · simp [h,eval] at ih ⊢; exact ih
  unfold canonical
  rw [show ∀ (l : Terms Key), eval f (l.insertionSort (fun a b => keyCode a.1 ≤ keyCode b.1)) = eval f l by
    intro l; exact ((List.perm_insertionSort _ l).map _).sum_eq, H,eval_collect]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem verified : ∀ d : Fin 9, canonical (tableMoment d) = canonical (rawMoment d) ∧
    (expand (List.replicate d.val 1)).all (fun e => decide (e.1.length ≤ d.val)) = true ∧
    (momentTable d).all (fun e => e.1.all (fun j => decide (0 < j))) = true := by decide +kernel

private noncomputable def model (x : ι → ℝ) (s : Finset ι) (j : ℕ) (k : Key) :=
  inclusion s.card j k.1 * orderVal x s k.2

private theorem eval_lifted (x : ι → ℝ) (s : Finset ι) (j r : ℕ) (l : List ℕ) :
    eval (model x s j) (lifted r l) = inclusion s.card j r * (l.map (powerSum x s)).prod := by
  rw [←expansion]
  simp only [eval,lifted,model,List.map_map,Function.comp_def]
  rw [←List.sum_map_mul_left]
  congr 1; exact List.map_congr_left (fun e _ => by ring)

private theorem table_eval (x : ι → ℝ) (s : Finset ι) (j d : ℕ) :
    eval (model x s j) (tableMoment d) =
      ((momentTable d).map fun e => (shapeCoeff s.card j e.2:ℝ)*(e.1.map (powerSum x s)).prod).sum := by
  unfold tableMoment
  induction momentTable d with
  | nil => rfl
  | cons a t ih =>
    rw [List.flatMap_cons, show ∀ (a b : Terms Key), eval (model x s j) (a++b) =
      eval (model x s j) a + eval (model x s j) b by intros; simp [eval], ih,eval_bind]
    simp only [List.map_cons,List.sum_cons,add_left_inj]
    simp_rw [eval_lifted]
    unfold shapeCoeff eval
    push_cast
    rw [←List.sum_map_mul_right]
    congr 1
    simp only [List.map_map,Function.comp_def]
    apply List.map_congr_left; intro e he; dsimp [inclusion]; push_cast; ring

private theorem average_terms (x : ι → ℝ) (s : Finset ι) (j : ℕ) (es : Terms (List ℕ)) :
    average s j (fun T => eval (orderVal x T) es) =
      eval (fun b => average s j (ordered x b)) es := by
  induction es with
  | nil => simp [eval,average]
  | cons e es ih =>
    change average s j (fun T => (e.2:ℝ) * ordered x e.1 T + eval (orderVal x T) es) = _
    rw [average_add,average_mul,ih]; rfl

/-- Exact moment of a uniformly sampled, without-replacement sum on a centered population. -/
theorem sampleMomentOfDegree (A : Finset ι) (x : ι → ℝ) (s d : ℕ)
    (hd : d ≤ 8) (hA : d ≤ A.card) (hs : s ≤ A.card) (h0 : ∑ i ∈ A, x i = 0) :
    average A s (fun T => (∑ i ∈ T, x i)^d) =
    ((shapeTerms A.card s d).map (fun e => (e.2:ℝ) * (e.1.map (powerSum x A)).prod)).sum := by
  obtain ⟨hcoeff,hlen,hpos⟩ := verified ⟨d,by omega⟩
  have ev (T : Finset ι) : (∑ i ∈ T, x i)^d = eval (orderVal x T) (expand (List.replicate d 1)) := by
    rw [expansion]; simp [List.map_replicate,powerSum,List.prod_replicate]
  simp_rw [ev]; rw [average_terms]
  have first : eval (fun b => average A s (ordered x b)) (expand (List.replicate d 1)) =
        eval (model x A s) (rawMoment d) := by
    simp only [eval,rawMoment,List.map_map,Function.comp_def,model,orderVal]
    congr 1
    apply List.map_congr_left
    intro e he
    rw [average_ordered x e.1 A s (by
      have h := of_decide_eq_true (List.all_eq_true.mp hlen e he)
      change e.1.length ≤ d at h
      omega) hs]
  rw [first,←canonical_eval _ (rawMoment d),←hcoeff,canonical_eval,table_eval]
  unfold shapeTerms
  simp only [List.map_map,Function.comp_def]
  have h1 : powerSum x A 1 = 0 := by simpa [powerSum] using h0
  generalize ht : momentTable d = ts at hpos ⊢
  clear ht
  induction ts with
  | nil => rfl
  | cons a ts ih =>
    simp only [List.all_cons,Bool.and_eq_true] at hpos
    specialize ih hpos.2
    by_cases h : a.1.all (fun i => decide (2 ≤ i)) = true
    · simp [h,ih]
    · have hn : ∃ i ∈ a.1, ¬ 2 ≤ i := by
        simpa [List.all_eq_true] using h
      obtain ⟨i,hi,hi'⟩ := hn
      have gt := of_decide_eq_true (List.all_eq_true.mp hpos.1 i hi)
      have ei : i=1 := by omega
      have z : 0 ∈ a.1.map (powerSum x A) := List.mem_map.mpr ⟨i,hi,by rw [ei,h1]⟩
      simp [h,List.prod_eq_zero z,ih]

theorem sampleMoment (A : Finset ι) (x : ι → ℝ) (s d : ℕ)
    (hd : d ≤ 8) (hA : 8 ≤ A.card) (hs : s ≤ A.card) (h0 : ∑ i ∈ A, x i = 0) :
    average A s (fun T => (∑ i ∈ T, x i)^d) =
    ((shapeTerms A.card s d).map (fun e => (e.2:ℝ) * (e.1.map (powerSum x A)).prod)).sum :=
  sampleMomentOfDegree A x s d hd (hd.trans hA) hs h0

end MMSFormal.MomentEight
