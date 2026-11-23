import MMSFormal.PartC_ExactVerification.PolynomialSigns.PackedSound
import MMSFormal.PartC_ExactVerification.PolynomialSigns.SignClosure

namespace MMSFormal.OneMark.Continuous.Linear
open Certificates.SignPolynomial

structure Bounds where
  bits : ℕ
  nx : ℕ
  nv : ℕ
  nz : ℕ
  nd : ℕ

def Bounds.base (b : Bounds) : ℤ := 2^(b.bits+1)
def Bounds.x (b : Bounds) := b.base^(b.nv*b.nz*b.nd)
def Bounds.v (b : Bounds) := b.base^(b.nz*b.nd)
def Bounds.z (b : Bounds) := b.base^b.nd

structure Side where
  zero : FrScalar
  terms : List FrScalar

structure Prepared where
  bounds : Bounds
  absolute : Side
  signed : Side

private def commonDen (es : List FrScalar) : ℕ :=
  es.foldl (fun m a => m.lcm a.k) 1

/-- An identically zero expression carrying the common denominator and slot degrees. -/
private def anchor (b : Bounds) (den : ℕ) : Expr :=
  .const 0 den * (.var 0 : Expr)^(b.nx-1) * (.var 1 : Expr)^(b.nv-1) *
    (.var 2 : Expr)^(b.nz-1) * (.var 3 : Expr)^(b.nd-1)

private def makeSide (x v z d : ℤ) (abs : Bool) (marker : Expr) (es : List FrScalar) : Side :=
  let zero := marker.scalar x v z d abs
  ⟨zero, es.map (fun a => FrScalar.add x v z d a zero)⟩

/-- Evaluate and homogenize each parameter expression once, before checking any
of the draw-control vectors on this box. -/
def prepare (b : Bounds) (es : List Expr) : Prepared :=
  let small := es.map (fun e => e.scalar 1 1 1 1 true)
  let zero := anchor b (commonDen small)
  ⟨b,makeSide 1 1 1 1 true zero small,
     makeSide b.x b.v b.z b.base false zero (es.map (fun e => e.scalar b.x b.v b.z b.base false))⟩

private def lin (marker : Expr) : List Expr → List ℤ → Expr
  | e::es, w::ws => Expr.const w 1 * (e + marker) + lin marker es ws
  | _, _ => marker

private def weighted (abs : Bool) (w x : ℤ) := (if abs then (w.natAbs:ℤ) else w)*x

private def dot (abs : Bool) : List FrScalar → List ℤ → ℤ
  | e::es, w::ws => weighted abs w e.n + dot abs es ws
  | _, _ => 0

private def Side.ready (s : Side) : Bool :=
  s.zero.n == 0 && s.terms.all (fun a => a.k == s.zero.k && a.deg == s.zero.deg)

def check (s : Prepared) (ws : List ℤ) : Bool :=
  let b := s.bounds
  let deg := s.absolute.zero.deg
  s.absolute.ready && s.signed.ready &&
    decide (deg.x+1 ≤ b.nx ∧ deg.v+1 ≤ b.nv ∧ deg.z+1 ≤ b.nz ∧ deg.d+1 ≤ b.nd ∧
      (dot true s.absolute.terms ws).natAbs < 2^b.bits) &&
    maskOK b.bits (b.nx*b.nv*b.nz*b.nd) (dot false s.signed.terms ws)

private theorem same_add (x v z d : ℤ) (a b : FrScalar) (hk : a.k = b.k) (hd : a.deg = b.deg) :
    FrScalar.add x v z d a b = ⟨a.n+b.n,b.k,b.deg⟩ := by
  rcases a with ⟨an,ak,ad⟩
  rcases b with ⟨bn,bk,bd⟩
  dsimp only at hk hd
  subst ak ad
  cases bd
  simp [FrScalar.add,Deg.max,Deg.sub,Deg.zval,Nat.div_self bk.pos]; rfl

private theorem apply_weight (x v z d : ℤ) (abs : Bool) (w : ℤ) (e : Expr) :
    (Expr.const w 1 * e).scalar x v z d abs =
    ⟨weighted abs w (e.scalar x v z d abs).n,(e.scalar x v z d abs).k,(e.scalar x v z d abs).deg⟩ := by
  cases he : e.scalar x v z d abs with
  | mk n k t =>
    change FrScalar.mul ⟨_,_,{}⟩ (e.scalar x v z d abs) = _
    rw [he]; cases t; simp [FrScalar.mul,weighted,Deg.add]

private theorem dot_eq (x v z d : ℤ) (abs : Bool) (marker : Expr) (es : List Expr) (ws : List ℤ)
    (h : (makeSide x v z d abs marker (es.map (fun e => e.scalar x v z d abs))).ready = true) :
    let s := makeSide x v z d abs marker (es.map (fun e => e.scalar x v z d abs))
    (lin marker es ws).scalar x v z d abs = ⟨dot abs s.terms ws, s.zero.k,s.zero.deg⟩ := by
  let zero := marker.scalar x v z d abs
  have ok := h
  simp only [makeSide,Side.ready,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_map,
    forall_exists_index,and_imp,forall_apply_eq_imp_iff₂] at ok
  induction es generalizing ws with
  | nil =>
    cases ws <;> simp only [lin,makeSide,List.map_nil,dot] <;> rw [←ok.1]
  | cons e es ih =>
    cases ws with
    | nil => simp only [lin,makeSide,List.map_cons,dot]; rw [←ok.1]
    | cons w ws =>
      have htail : (makeSide x v z d abs marker (es.map (fun e => e.scalar x v z d abs))).ready = true := by
        simpa only [makeSide,Side.ready,List.map_cons,List.all_cons,Bool.and_eq_true] using
          And.intro (Bool.and_eq_true_iff.mp h).1 (Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp h).2)).2
      have ih' := ih ws htail ⟨ok.1, fun a ha => ok.2 _ (List.mem_cons_of_mem _ ha)⟩
      have both := Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp h).2)).1)
      have k_eq : ((e+marker).scalar x v z d abs).k = zero.k := beq_iff_eq.mp both.1
      have d_eq : ((e+marker).scalar x v z d abs).deg = zero.deg := beq_iff_eq.mp both.2
      change FrScalar.add x v z d ((Expr.const w 1*(e+marker)).scalar x v z d abs)
        ((lin marker es ws).scalar x v z d abs) = _
      rw [apply_weight,ih',same_add]
      · rfl
      · exact k_eq
      · exact d_eq

noncomputable def evalSum (es : List Expr) (ws : List ℤ) (x v z d : ℝ) :=
  (List.zipWith (fun (e:Expr) (w:ℤ) => (w:ℝ)*e.val x v z d) es ws).sum

private theorem lin_val (b : Bounds) (den : ℕ) (x v z d : ℝ) (es : List Expr) (ws : List ℤ) :
    (lin (anchor b den) es ws).val x v z d = evalSum es ws x v z d := by
  have hz : (anchor b den).val x v z d = 0 := by simp [anchor,Expr.val]
  induction es generalizing ws with
  | nil => cases ws <;> simp [lin,evalSum,hz]
  | cons e es ih =>
    cases ws with
    | nil => simp [lin,evalSum,hz]
    | cons w ws =>
      change ((w:ℝ)/(max 1 1 : ℕ))*(_+(anchor b den).val x v z d)+(lin _ es ws).val x v z d = _
      simp [ih,evalSum,hz]

private theorem fits_mono {p : P} {a b c d A B C D : ℕ} (h : Fits p a b c d)
    (ha : a≤A) (hb : b≤B) (hc : c≤C) (hd : d≤D) : Fits p A B C D := by
  refine ⟨h.1.trans ha, fun row hr => ?_⟩
  obtain ⟨len,rowfit⟩ := h.2 row hr
  exact ⟨len.trans hb,fun col hcol => ⟨(rowfit col hcol).1.trans hc,
    fun slot hs => ((rowfit col hcol).2 slot hs).trans hd⟩⟩

theorem nonneg (b : Bounds) (es : List Expr) (ws : List ℤ) (h : check (prepare b es) ws = true)
    {x v z d : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (hz : 0 ≤ z ∧ z ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1) : 0 ≤ evalSum es ws x v z d := by
  let m := commonDen (es.map (fun e => e.scalar 1 1 1 1 true))
  let e := lin (anchor b m) es ws
  obtain ⟨⟨⟨ha,hs⟩,sizes⟩,passed⟩ := (by simpa only [check,Bool.and_eq_true,decide_eq_true_eq] using h)
  obtain ⟨ex,ev,ez,ed,small⟩ := sizes
  have ea := dot_eq 1 1 1 1 true (anchor b m) es ws ha
  have es' := dot_eq b.x b.v b.z b.base false (anchor b m) es ws hs
  have deq := congrArg FrScalar.deg ea
  have an := congrArg FrScalar.n ea
  have sn := congrArg FrScalar.n es'
  change (e.scalar 1 1 1 1 true).deg = (prepare b es).absolute.zero.deg at deq
  change (e.scalar 1 1 1 1 true).n = dot true (prepare b es).absolute.terms ws at an
  change (e.scalar b.x b.v b.z b.base false).n = dot false (prepare b es).signed.terms ws at sn
  rw [←deq] at ex ev ez ed
  rw [←an] at small
  rw [←sn] at passed
  have hdeg := (scalar_meta e 1 1 1 1 true).2
  change (e.scalar 1 1 1 1 true).deg.x+1 ≤ _ at ex
  change (e.scalar 1 1 1 1 true).deg.v+1 ≤ _ at ev
  change (e.scalar 1 1 1 1 true).deg.z+1 ≤ _ at ez
  change (e.scalar 1 1 1 1 true).deg.d+1 ≤ _ at ed
  rw [hdeg] at ex ev ez ed
  have hmag : absSum e.compile.n ≤ (e.scalar 1 1 1 1 true).n.natAbs := by
    exact_mod_cast (compile_norm_le e).trans (Int.le_natAbs : _)
  have hb : 0 ≤ b.base := by unfold Bounds.base; positivity
  have checked := packed_nonnegative e.compile.n b.nx b.nv b.nz b.nd b.bits
    (fits_mono (compile_fits e) ex ev ez ed) (hmag.trans_lt small) (by
      change maskOK _ _ (evalZ b.x b.v b.z b.base e.compile.n) = true
      rw [scalar_signed (x:=b.x) (v:=b.v) (z:=b.z) (pow_nonneg hb _) (pow_nonneg hb _) (pow_nonneg hb _) hb e]
      exact passed)
  exact (lin_val b m x v z d es ws) ▸ expr_nonnegative_cube e checked hx hv hz hd

end MMSFormal.OneMark.Continuous.Linear
