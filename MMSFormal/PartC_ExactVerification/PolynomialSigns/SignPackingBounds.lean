import MMSFormal.PartC_ExactVerification.PolynomialSigns.SignPackedEvaluate
import MMSFormal.PartC_ExactVerification.PolynomialSigns.SignPackingModel

namespace MMSFormal.Certificates.SignPolynomial


private theorem weight_cons (f : α → ℕ) (x : α) (xs : List α) :
    weight f (x::xs) = f x + weight f xs := by simp [weight]
private theorem weight_nil (f : α → ℕ) : weight f [] = 0 := rfl

private structure Norm (o : Ops α) (f : α → ℕ) : Prop where
  zero : f o.zero=0
  const : ∀ n, f (o.const n)=n.natAbs
  add : ∀ a b, f (o.add a b) ≤ f a + f b
  mul : ∀ a b, f (o.mul a b) ≤ f a * f b

private theorem norm_lists {o : Ops α} {f : α → ℕ} (s : Norm o f) : Norm (lists o) (weight f) := by
  have add (xs ys : List α) : weight f (plus o.add xs ys) ≤ weight f xs+weight f ys := by
    induction xs generalizing ys with
    | nil => simp [plus,weight_nil]
    | cons x xs ih => cases ys with
      | nil => simp [plus,weight_nil]
      | cons y ys => simp only [plus,weight_cons]; have := ih ys; have := s.add x y; omega
  have scale (x : α) (ys : List α) : weight f (ys.map (o.mul x)) ≤ f x * weight f ys := by
    induction ys with
    | nil => simp [weight_nil]
    | cons y ys ih => simp only [List.map_cons,weight_cons,Nat.mul_add]; exact Nat.add_le_add (s.mul x y) ih
  refine ⟨rfl,fun n => by change weight f [o.const n]=_; simp [weight_cons,weight_nil,s.const],add,?_⟩
  intro xs ys
  change weight f (times o ys xs) ≤ _
  induction xs with
  | nil => simp [times,weight_nil]
  | cons x xs ih =>
    cases xs with
    | nil => simpa [times,weight_cons,weight_nil] using scale x ys
    | cons y ys' =>
      rw [times]
      refine (add _ _).trans ?_
      simp only [weight_cons,s.zero,zero_add,Nat.add_mul]
      exact Nat.add_le_add (scale x ys) (by simpa only [weight_cons,Nat.add_mul] using ih)

private theorem normP : Norm ops absSum :=
  norm_lists (norm_lists (norm_lists (norm_lists (o:=integers)
    ⟨rfl,fun _ => rfl,Int.natAbs_add_le,fun a b => (Int.natAbs_mul a b).le⟩)))

private theorem max_self (a : Deg) : a.max a = a := by ext <;> simp [Deg.max]
private theorem max_left (a b : Deg) : a.le (a.max b) :=
  ⟨le_max_left ..,le_max_left ..,le_max_left ..,le_max_left ..⟩
private theorem max_right (a b : Deg) : b.le (a.max b) :=
  ⟨le_max_right ..,le_max_right ..,le_max_right ..,le_max_right ..⟩

private theorem plus_length (f : α → α → α) (xs ys : List α) :
    (plus f xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [plus]
  | cons x xs ih => cases ys with
    | nil => simp [plus]
    | cons y ys => simp [plus,ih]

private theorem times_length (o : Ops α) (xs ys : List α) :
    (times o ys xs).length ≤ xs.length+ys.length-1 := by
  induction xs with
  | nil => simp [times]
  | cons x xs ih =>
    cases xs with
    | nil => simp [times]
    | cons y xs => rw [times,plus_length]; simp only [List.length_map,List.length_cons] at *; omega

private theorem allPlus (f : α → α → α) {S : α → Prop}
    (hf : ∀ a b, S a → S b → S (f a b)) (xs ys : List α)
    (hx : ∀ a ∈ xs,S a) (hy : ∀ b ∈ ys,S b) : ∀ c ∈ plus f xs ys,S c := by
  induction xs generalizing ys with
  | nil => exact hy
  | cons x xs ih => cases ys with
    | nil => exact hx
    | cons y ys =>
      simp only [List.forall_mem_cons,plus] at *
      exact ⟨hf _ _ hx.1 hy.1,ih ys hx.2 hy.2⟩

private theorem allTimes (o : Ops α) {A B S : α → Prop}
    (h0 : S o.zero) (ha : ∀ a b, S a → S b → S (o.add a b))
    (hm : ∀ a b, A a → B b → S (o.mul a b)) (xs ys : List α)
    (hx : ∀ a ∈ xs,A a) (hy : ∀ b ∈ ys,B b) : ∀ c ∈ times o ys xs,S c := by
  have map (a : α) (h : A a) : ∀ v ∈ ys.map (o.mul a),S v := by
    simpa only [List.forall_mem_map] using fun b hb => hm a b h (hy b hb)
  induction xs with
  | nil => simp [times]
  | cons x xs ih =>
    obtain ⟨hh,hxs⟩ := List.forall_mem_cons.mp hx
    cases xs with
    | nil => exact map _ hh
    | cons y xs => exact allPlus _ ha _ _ (map _ hh) (List.forall_mem_cons.mpr ⟨h0,ih hxs⟩)

private structure Span (o : Ops α) (S : α → Deg → Prop) : Prop where
  mono : ∀ {a b p}, a.le b → S p a → S p b
  zero : ∀ a, S o.zero a
  const : ∀ n a, S (o.const n) a
  add : ∀ {p q a b}, S p a → S q b → S (o.add p q) (a.max b)
  mul : ∀ {p q a b}, S p a → S q b → S (o.mul p q) (a.add b)

private def listed (S : α → Deg → Prop) (axis : Deg → ℕ) (p : List α) (a : Deg) :=
  p.length ≤ axis a+1 ∧ ∀ x ∈ p, S x a
private theorem listed_span {o : Ops α} {S : α → Deg → Prop} (s : Span o S) (axis : Deg → ℕ)
    (hmono : ∀ {a b : Deg}, a.le b → axis a ≤ axis b)
    (hmax : ∀ a b, axis (a.max b) = max (axis a) (axis b))
    (hadd : ∀ a b, axis (a.add b) = axis a + axis b) :
    Span (lists o) (listed S axis) := by
  constructor
  · intro a b p h hp
    exact ⟨hp.1.trans (by have := hmono h; omega), fun x hx => s.mono h (hp.2 x hx)⟩
  · intro a; exact ⟨by simp [lists],by simp [lists]⟩
  · intro z a; exact ⟨by simp [lists], by simpa [lists] using s.const z a⟩
  · intro p q a b hp hq
    refine ⟨?_, ?_⟩
    · change (plus o.add p q).length ≤ _
      rw [plus_length,hmax]
      have := hp.1; have := hq.1; omega
    · apply allPlus o.add (S:=fun x => S x (a.max b)) (fun x y hx hy => by simpa only [max_self] using s.add hx hy) p q
      · exact fun i hi => s.mono (max_left _ _) (hp.2 i hi)
      · exact fun i hi => s.mono (max_right _ _) (hq.2 i hi)
  · intro p q a b hp hq
    refine ⟨(times_length o p q).trans ?_, ?_⟩
    · rw [hadd]; have := hp.1; have := hq.1; omega
    · exact allTimes o (s.zero _) (fun x y hx hy => by simpa only [max_self] using s.add hx hy)
        (fun _ _ h k => s.mul h k) _ _ hp.2 hq.2

private def box := listed (listed (listed (listed (fun (_ : ℤ) (_ : Deg) => True) Deg.d)
  Deg.z) Deg.v) Deg.x

private theorem spanP : Span ops box := by
  apply listed_span _ _ (fun h => h.1) (fun _ _ => rfl) (fun _ _ => rfl)
  apply listed_span _ _ (fun h => h.2.1) (fun _ _ => rfl) (fun _ _ => rfl)
  apply listed_span _ _ (fun h => h.2.2.1) (fun _ _ => rfl) (fun _ _ => rfl)
  apply listed_span _ _ (fun h => h.2.2.2) (fun _ _ => rfl) (fun _ _ => rfl)
  constructor <;> intros <;> trivial

private theorem fits_of_box {p : P} {a : Deg} (h : box p a) :
    Fits p (a.x+1) (a.v+1) (a.z+1) (a.d+1) := by
  refine ⟨h.1,fun v hv => ⟨(h.2 _ hv).1,fun z hz => ⟨((h.2 _ hv).2 _ hz).1,?_⟩⟩⟩
  exact fun d hd => (((h.2 _ hv).2 _ hz).2 _ hd).1


private def Deg.mult (a : Deg) (n : ℕ) : Deg := ⟨a.x*n,a.v*n,a.z*n,a.d*n⟩
private theorem deg_zeroadd (a : Deg) : ({} : Deg).add a=a := by ext <;> simp [Deg.add]
private theorem deg_zeromax (a : Deg) : ({} : Deg).max a=a := by ext <;> simp [Deg.max]
private theorem deg_subadd {a b : Deg} (h : a.le b) : (b.sub a).add a = b := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  ext <;> simp [Deg.add,Deg.sub] <;> omega

private theorem box_pow {p : P} {a : Deg} (h : box p a) (n : ℕ) : box (ppow p n) (a.mult n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact spanP.const _ _
  | one => simpa [ppow,Deg.mult] using h
  | more n _ ih =>
    rw [ppow]
    convert spanP.mul h ih using 2 <;> ext <;> simp [Deg.add,Deg.mult,Nat.mul_add] <;> omega

private theorem norm_pow (p : P) (n : ℕ) : absSum (ppow p n) ≤ absSum p^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [ppow,normP.const]
  | one => simp [ppow]
  | more n _ ih =>
    rw [ppow,pow_succ]
    exact (normP.mul ..).trans (by simpa only [Nat.mul_comm (absSum p)] using Nat.mul_le_mul_left (absSum p) ih)

private theorem lift1_box {p axis : P} {a b : Deg} (h : box p a) (g : box axis b) (n : ℕ) :
    box (lift1 axis n p) ((b.mult n).add a) := by
  unfold lift1
  split <;> rename_i he
  · subst n; simpa [Deg.add,Deg.mult] using h
  have ho : box (ops.add (ops.const 1) axis) b := by
    simpa only [deg_zeromax] using spanP.add (spanP.const 1 {}) g
  exact spanP.mul (box_pow ho n) h
private theorem lift1_norm (p axis : P) (k : ℕ) (ha : absSum axis=1) :
    absSum (lift1 axis k p) ≤ 2^k*absSum p := by
  unfold lift1
  split <;> rename_i he
  · simp [he]
  have h : absSum (ops.add (ops.const 1) axis) ≤ 2 := by
    simpa [normP.const,ha] using normP.add (ops.const 1) axis
  exact (normP.mul ..).trans (Nat.mul_le_mul_right _ ((norm_pow _ _).trans (Nat.pow_le_pow_left h _)))
private theorem lift_box (p : P) (m a : Deg) (h : box p a) : box (liftTo m p) (m.add a) := by
  have hX : box X {x:=1} := by simp [box,listed,X]
  have hV : box V {v:=1} := by simp [box,listed,V]
  have hZ : box Z {z:=1} := by simp [box,listed,Z]
  have hD : box D {d:=1} := by simp [box,listed,D]
  unfold liftTo
  convert lift1_box (lift1_box (lift1_box (lift1_box h hX m.x) hV m.v) hZ m.z) hD m.d using 1 <;>
    ext <;> simp [Deg.add,Deg.mult]
private theorem lift_norm (p : P) (a : Deg) :
    absSum (liftTo a p) ≤ 2^a.x*2^a.v*2^a.z*2^a.d*absSum p := by
  unfold liftTo
  calc
    _ ≤ 2^a.d * (2^a.z * (2^a.v * (2^a.x * absSum p))) :=
      (lift1_norm _ D _ rfl).trans (Nat.mul_le_mul_left _ ((lift1_norm _ Z _ rfl).trans
      (Nat.mul_le_mul_left _ ((lift1_norm _ V _ rfl).trans (Nat.mul_le_mul_left _ (lift1_norm _ X _ rfl))))))
    _ = _ := by ring

private theorem scale_box {p : P} {a : Deg} (h : box p a) (k : ℕ) : box (scaleP k p) a := by
  unfold scaleP; split
  · exact h
  · simpa only [deg_zeroadd] using spanP.mul (spanP.const (k:ℤ) {}) h
private theorem scale_norm (p : P) (k : ℕ) : absSum (scaleP k p) ≤ k*absSum p := by
  unfold scaleP; split <;> rename_i he
  · simp [he]
  · simpa [normP.const] using normP.mul (ops.const (k:ℤ)) p

private def Fr.fits (p : Fr) := box p.n p.deg
private theorem mul_fits {p q : Fr} (hp : p.fits) (hq : q.fits) : (p.mul q).fits := spanP.mul hp hq
private theorem add_fits {p q : Fr} (hp : p.fits) (hq : q.fits) : (p.add q).fits := by
  let m := p.deg.max q.deg
  have a := lift_box p.n (m.sub p.deg) p.deg hp
  have b := lift_box q.n (m.sub q.deg) q.deg hq
  rw [deg_subadd (max_left p.deg q.deg)] at a
  rw [deg_subadd (max_right p.deg q.deg)] at b
  dsimp only [Fr.fits,Fr.add]
  simpa only [max_self] using spanP.add (scale_box a _) (scale_box b _)
private theorem pow_fits {p : Fr} (h : p.fits) (n : ℕ) : (p.pow n).fits := by
  induction n using Nat.twoStepInduction with
  | zero => exact spanP.const _ _
  | one => exact h
  | more n _ ih => exact mul_fits h ih
theorem compile_fits (e : Expr) : Fits e.compile.n (e.compile.deg.x+1) (e.compile.deg.v+1)
    (e.compile.deg.z+1) (e.compile.deg.d+1) := by
  apply fits_of_box; change e.compile.fits
  induction e with
  | const n k => exact spanP.const _ _
  | var i => fin_cases i <;> simp [Expr.compile,Fr.fits,box,listed,X,V,Z,D]
  | mul a b ha hb => exact mul_fits ha hb
  | add a b ha hb => exact add_fits ha hb
  | neg a ha =>
      change box (ops.mul (ops.const (-1)) a.compile.n) a.compile.deg
      simpa only [deg_zeroadd] using spanP.mul (spanP.const (-1) {}) ha
  | pow a n ha => exact pow_fits ha n

private def major (p : Fr) (a : FrScalar) := (absSum p.n : ℤ) ≤ a.n
private theorem major_mul {p q : Fr} {a b : FrScalar} (h : major p a) (g : major q b) :
    major (p.mul q) (a.mul b) := by
  have bound : (absSum (ops.mul p.n q.n):ℤ) ≤ (absSum p.n:ℤ)*(absSum q.n:ℤ) := by
    exact_mod_cast normP.mul p.n q.n
  exact bound.trans (mul_le_mul h g (by positivity) ((Int.natCast_nonneg _).trans h))
private theorem major_pow {p : Fr} {a : FrScalar} (h : major p a) (n : ℕ) :
    major (p.pow n) (a.pow n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact le_rfl
  | one => exact h
  | more n _ ih => exact major_mul h ih
private theorem int_lift (p : P) (a : Deg) :
    (absSum (liftTo a p):ℤ) ≤ a.zval 1 1 1 1*(absSum p : ℤ) := by
  dsimp [Deg.zval]
  exact_mod_cast lift_norm p a
private theorem major_add {p q : Fr} {a b : FrScalar} (h : major p a) (g : major q b)
    (hpk : a.k=p.k) (hpd : a.deg=p.deg) (hqk : b.k=q.k) (hqd : b.deg=q.deg) :
    major (p.add q) (FrScalar.add 1 1 1 1 a b) := by
  dsimp only [major,Fr.add,FrScalar.add]
  rw [hpk,hpd,hqk,hqd]
  let m := p.deg.max q.deg
  let k := Nat.lcm p.k q.k
  have one {p : Fr} {z : ℤ} (h : (absSum p.n:ℤ) ≤ z) :
      (absSum (scaleP (k/p.k) (liftTo (m.sub p.deg) p.n)) : ℤ) ≤
      (k/p.k:ℕ)*((m.sub p.deg).zval 1 1 1 1*z) := by
    have hs : (absSum (scaleP (k/p.k) (liftTo (m.sub p.deg) p.n)):ℤ) ≤
        (k/p.k:ℕ)*(absSum (liftTo (m.sub p.deg) p.n):ℤ) := by exact_mod_cast scale_norm _ _
    have hpos : 0 ≤ (m.sub p.deg).zval 1 1 1 1 := by dsimp [Deg.zval]; positivity
    exact hs.trans (mul_le_mul_of_nonneg_left ((int_lift _ _).trans (mul_le_mul_of_nonneg_left h hpos)) (by positivity))
  refine le_trans ?_ (add_le_add (one h) (one g))
  exact_mod_cast normP.add _ _

theorem compile_norm_le (e : Expr) : (absSum e.compile.n : ℤ) ≤ (e.scalar 1 1 1 1 true).n := by
  change major e.compile _
  induction e with
  | const n k => simp [major,Expr.compile,Expr.scalar,normP.const]
  | var i => fin_cases i <;> exact le_rfl
  | add a b ha hb =>
    obtain ⟨ha₁,ha₂⟩ := scalar_meta a 1 1 1 1 true
    obtain ⟨hb₁,hb₂⟩ := scalar_meta b 1 1 1 1 true
    exact major_add ha hb ha₁ ha₂ hb₁ hb₂
  | mul a b ha hb => exact major_mul ha hb
  | neg a ha =>
    have h : (absSum (ops.mul (ops.const (-1)) a.compile.n):ℤ) ≤ (absSum a.compile.n:ℤ) := by
      exact_mod_cast (by simpa [normP.const] using normP.mul (ops.const (-1)) a.compile.n)
    exact h.trans ha
  | pow a n ha => exact major_pow ha n

end MMSFormal.Certificates.SignPolynomial
