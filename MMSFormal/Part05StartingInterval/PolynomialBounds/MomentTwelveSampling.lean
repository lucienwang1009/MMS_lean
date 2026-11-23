import MMSFormal.Part05StartingInterval.PolynomialBounds.MomentEightSampling
import MMSFormal.PartC_ExactVerification.MomentIdentities.MomentTwelveShapes

namespace MMSFormal.MomentTwelve
open Finset MMS.Sampling MMSFormal.MomentEight
open private ordered average_ordered inclusion from MMSFormal.Part03Sampling.FiniteSampling
open private Terms eval orderVal expand expansion lifted rawMoment model eval_lifted
  average_terms collect eval_collect bindTerms eval_bind Key from MMSFormal.Part05StartingInterval.PolynomialBounds.MomentEightSampling

open MMSFormal.MomentEight (shapeCoeff)

private def tableMoment (d : ℕ) : Terms Key :=
  (momentTable d).flatMap fun e => bindTerms e.2 (fun j => lifted j e.1)

private def keyCode (k : Key) : ℕ := k.1 * 13^13 + k.2.foldl (fun a b => 13*a+b) 0

private def normalizeBucket (ts : Terms Key) :=
  ((collect ts).filter (fun e => decide (e.2 ≠ 0))).insertionSort (fun a b => keyCode a.1 ≤ keyCode b.1)

private theorem normalizeBucket_eval (f : Key → ℝ) (ts : Terms Key) : eval f (normalizeBucket ts) = eval f ts := by
  have H (l : Terms Key) : eval f (l.filter (fun e => decide (e.2 ≠ 0))) = eval f l := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      by_cases h : e.2=0
      · simp [h,eval] at ih ⊢; exact ih
      · simp [h,eval] at ih ⊢; exact ih
  unfold normalizeBucket
  rw [show ∀ (l : Terms Key), eval f (l.insertionSort (fun a b => keyCode a.1 ≤ keyCode b.1)) = eval f l by
    intro l; exact ((List.perm_insertionSort _ l).map _).sum_eq, H,eval_collect]

/-- Subdivide by the label count and partition length before collecting equal terms. -/
private def bit (i : ℕ) (e : Key × ℤ) := (16*e.1.1+e.1.2.length).testBit i

private def buckets : ℕ → Terms Key → Terms Key
  | 0, es => normalizeBucket es
  | i+1, es => buckets i (es.filter (fun e => !(bit i e))) ++ buckets i (es.filter (bit i))

@[irreducible] private def canonical : Terms Key → Terms Key := buckets 8

private theorem canonical_eval (f : Key → ℝ) (es : Terms Key) : eval f (canonical es) = eval f es := by
  have partition (i : ℕ) (ts : Terms Key) :
      eval f (ts.filter (fun e => !(bit i e))) + eval f (ts.filter (bit i)) = eval f ts := by
    induction ts with
    | nil => simp [eval]
    | cons a ts ih => cases h : bit i a <;> simp [h,eval] at ih ⊢ <;> linarith
  have all (i : ℕ) (ts : Terms Key) : eval f (buckets i ts) = eval f ts := by
    induction i generalizing ts with
    | zero => exact normalizeBucket_eval f ts
    | succ i ih =>
      unfold buckets
      rw [show ∀ a b, eval f (a++b) = eval f a + eval f b by intros; simp [eval],ih,ih,partition]
  unfold canonical
  exact all 8 es

variable {ι : Type*} [DecidableEq ι]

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


/-- Checks the coefficient identity on ordered tuples of distinct population labels. -/
def coefficientsCorrect (d : ℕ) : Bool :=
  decide (canonical (tableMoment d) = canonical (rawMoment d)) &&
  (expand (List.replicate d 1)).all (fun e => decide (e.1.length ≤ d)) &&
  (momentTable d).all (fun e => e.1.all (fun j => decide (0 < j)))

/-- Exact moment of a uniformly sampled, without-replacement sum on a centered population. -/
theorem sampleMoment_of_checked (A : Finset ι) (x : ι → ℝ) (s d : ℕ)
    (verified : coefficientsCorrect d = true) (hA : d ≤ A.card) (hs : s ≤ A.card) (h0 : ∑ i ∈ A, x i = 0) :
    average A s (fun T => (∑ i ∈ T, x i)^d) =
    ((shapeTerms A.card s d).map (fun e => (e.2:ℝ) * (e.1.map (powerSum x A)).prod)).sum := by
  simp only [coefficientsCorrect,Bool.and_eq_true,decide_eq_true_eq] at verified
  obtain ⟨⟨hcoeff,hlen⟩,hpos⟩ := verified
  have ev (T : Finset ι) : (∑ i ∈ T, x i)^d = eval (orderVal x T) (expand (List.replicate d 1)) := by
    rw [expansion]; simp [List.map_replicate,powerSum,List.prod_replicate]
  simp_rw [ev]; rw [average_terms]
  have first : eval (fun b => average A s (ordered x b)) (expand (List.replicate d 1)) =
        eval (model x A s) (rawMoment d) := by
    simp only [eval,rawMoment,List.map_map,Function.comp_def,model,orderVal]
    apply congrArg List.sum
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

end MMSFormal.MomentTwelve
