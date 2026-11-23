import MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedFast

namespace MMSFormal.MomentTwelve.Fixed
open OneMark.Continuous.Linear Certificates.SignPolynomial
open OneMark.Continuous (scaledWeight)
open private cached compact cache_eq compact_correct UnitCache.test from MMSFormal.PartC_ExactVerification.FixedMoments.MomentTwelveFixedCache
open private scaledWeight_cast from MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkFast

noncomputable def integerValue {β} (Y : β → ℝ) : List β → List ℤ → ℝ
  | k::ks,w::ws => (w:ℝ)*Y k + integerValue Y ks ws
  | _,_ => 0

def projected (n : ℕ) : List (List ℤ) → List ℤ → List ℤ
  | row::rs,w::ws => List.zipWith (fun x y => w*x+y) row (projected n rs ws)
  | _,_ => List.replicate n 0

private theorem rowLen {n : ℕ} (rs : List (List ℤ)) (h : ∀ x∈rs, x.length=n) (ws : List ℤ) :
    (projected n rs ws).length = n := by
  induction rs generalizing ws with
  | nil => cases ws <;> simp [projected]
  | cons r rs ih =>
    cases ws with
    | nil => simp [projected]
    | cons w ws => simp [projected,h _ (.head _),ih (fun a ha => h a (.tail _ ha))]

private theorem value_zip {β} (Y : β → ℝ) (keys : List β) (a : ℤ) (us vs : List ℤ)
    (hu : us.length=keys.length) (hv : vs.length=keys.length) :
    integerValue Y keys (List.zipWith (fun x y => a*x+y) us vs) =
      (a:ℝ)*integerValue Y keys us + integerValue Y keys vs := by
  induction keys generalizing us vs with
  | nil => simp [integerValue]
  | cons k ks ih =>
    cases us with
    | nil => simp at hu
    | cons u us =>
      cases vs with
      | nil => simp at hv
      | cons v vs =>
        simp only [List.length_cons,Nat.succ.injEq] at hu hv
        simp only [integerValue,List.zipWith_cons_cons,Int.cast_add,Int.cast_mul,ih _ _ hu hv]
        ring

private theorem value_zero {β} (Y : β → ℝ) (ks : List β) :
    integerValue Y ks (List.replicate ks.length 0)=0 := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp [integerValue,List.replicate_succ,ih]

theorem projected_value {β γ} (Y : β → ℝ) (ks : List β) (gs : List γ) (ws : List ℤ)
    (col : γ → List ℤ) (f : γ → ℝ) (D : ℝ)
    (hlen : ∀ g ∈ gs, (col g).length = ks.length)
    (eq : ∀ g ∈ gs, integerValue Y ks (col g) = D*f g) :
    integerValue Y ks (projected ks.length (gs.map col) ws) = D*integerValue f gs ws := by
  induction gs generalizing ws with
  | nil => cases ws <;> simp [projected,integerValue,value_zero]
  | cons g gs ih =>
    cases ws with
    | nil => simp [projected,integerValue,value_zero]
    | cons w ws =>
      have tail := rowLen (gs.map col) (fun u hu => by
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
        exact hlen t (.tail _ ht)) ws
      simp only [List.map_cons,projected,integerValue]
      rw [value_zip Y ks w _ _ (hlen _ (.head _)) tail,eq _ (.head _),
        ih ws (fun t ht => hlen t (.tail _ ht)) (fun t ht => eq t (.tail _ ht))]
      ring

def integerWeights (es : Weighted (List ℕ)) (D : ℕ) : List ℤ :=
  es.map (fun e => scaledWeight e.2 D)

theorem integerWeights_value (es : Weighted (List ℕ)) (D : ℕ) (Y : List ℕ → ℝ)
    (den : ∀ e ∈ es, e.2.den ∣ D) :
    integerValue Y (es.map Prod.fst) (integerWeights es D) = D*weightedValue es Y := by
  induction es with
  | nil => simp [integerWeights,integerValue,weightedValue]
  | cons e es ih =>
    change (scaledWeight e.2 D:ℝ)*Y e.1 +
      integerValue Y (es.map Prod.fst) (integerWeights es D) = _
    rw [scaledWeight_cast _ D (den _ (.head _)),ih (fun t ht => den t (.tail _ ht))]
    simp only [weightedValue,List.map_cons,List.sum_cons]
    ring

noncomputable def unitSign (ws : List ℤ) := UnitCache.test cached ws

attribute [local irreducible] cached

theorem unitSign_sound (ws : List ℤ) (ok : unitSign ws = true) (t : Fin 4 → ℝ)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ 1) : 0 ≤ integerValue (sym t) unitKeys ws := by
  rw [unitSign,cache_eq,compact_correct] at ok
  have h := OneMark.Continuous.Linear.nonneg _ _ _ ok (ht 0) (ht 1) (ht 2) (ht 3)
  have beq (g : List ℕ) :
      (symExpr (fun _ => 0) (fun _ => 1) g).val (t 0) (t 1) (t 2) (t 3) = sym t g := by
    rw [symExpr_val]
    have et : ![t 0,t 1,t 2,t 3] = t := by funext i; fin_cases i <;> rfl
    simp only [Rat.cast_zero,Rat.cast_one,sub_zero,mul_one,zero_add,et]
  have step (ks : List (List ℕ)) (vs : List ℤ) :
      evalSum (ks.map (symExpr (fun _ => 0) (fun _ => 1))) vs (t 0) (t 1) (t 2) (t 3) =
        integerValue (sym t) ks vs := by
    induction ks generalizing vs with
    | nil => cases vs <;> rfl
    | cons k ks ih => cases vs with
      | nil => rfl
      | cons w ws =>
        change (w:ℝ)*(symExpr (fun _ => 0) (fun _ => 1) k).val _ _ _ _ + evalSum _ _ _ _ _ _ = _+_
        rw [beq,ih]
  exact (step _ ws) ▸ h

end MMSFormal.MomentTwelve.Fixed
