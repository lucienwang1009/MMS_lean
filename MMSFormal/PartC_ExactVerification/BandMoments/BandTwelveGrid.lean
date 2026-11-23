import MMSFormal.PartC_ExactVerification.Bernstein.MomentTwelveBernstein
import MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkFast

namespace MMSFormal.MomentTwelve.Band
open Finset Bernstein
open OneMark.Continuous (scaledWeight)
open private scaledWeight_cast from MMSFormal.PartC_ExactVerification.OneMark.ContinuousOneMarkFast

abbrev Grid := List (List ℚ)
def powers (lo hi : ℚ) : Grid :=
  (List.finRange 11).map (fun i => (List.range 11).map (powerControl 10 lo hi i))

def denominatorList : List ℚ → ℕ
  | [] => 1
  | q::qs => q.den.lcm (denominatorList qs)

private theorem den_pos (ts : List ℚ) : 0 < denominatorList ts := by
  induction ts with | nil => decide | cons q ts ih => exact Nat.lcm_pos q.den_pos ih

private theorem den_dvd {ts : List ℚ} {q : ℚ} (h : q ∈ ts) : q.den ∣ denominatorList ts := by
  induction ts with
  | nil => simp at h
  | cons a as ih =>
    rw [denominatorList]
    rcases List.mem_cons.mp h with rfl | h
    · apply Nat.dvd_lcm_left
    · exact dvd_trans (ih h) (Nat.dvd_lcm_right _ _)

structure DrawGrid where
  den : ℕ
  table : List (List ℤ)

def drawGrid (lo hi : ℚ) : DrawGrid :=
  let ts := powers lo hi
  let den := denominatorList ts.flatten
  ⟨den,ts.map (fun l => l.map (fun q => scaledWeight q den))⟩

def DrawGrid.entry (g : DrawGrid) (i : Fin 11) (d : ℕ) : ℤ := (g.table.getD i.val []).getD d 0

def DrawGrid.unit (g : DrawGrid) : ℤ := 24*(g.den:ℤ)^4

def DrawGrid.sym (g : DrawGrid) (q : DrawIndex) (v : Fin 4 → ℕ) : ℤ :=
  ∑ σ : Equiv.Perm (Fin 4), ∏ i, g.entry (q i) (v (σ i))

private theorem entry_eq (lo hi : ℚ) (i : Fin 11) (d : ℕ) (hd : d ≤ 10) :
    ((drawGrid lo hi).entry i d : ℝ) = ((drawGrid lo hi).den:ℝ)*(powerControl 10 lo hi i d:ℝ) := by
  let q := powerControl 10 lo hi i d
  have hmem : q ∈ (powers lo hi).flatten := List.mem_flatten.mpr
    ⟨_,List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩,List.mem_map.mpr ⟨d,List.mem_range.mpr (by omega),rfl⟩⟩
  have he : (drawGrid lo hi).entry i d = scaledWeight q (drawGrid lo hi).den := by
    unfold DrawGrid.entry drawGrid powers
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem,i.isLt,show d<11 by omega,q]
  rw [he]
  exact scaledWeight_cast q (drawGrid lo hi).den (den_dvd hmem)

theorem unit_pos (lo hi : ℚ) : 0 < ((drawGrid lo hi).unit:ℝ) := by
  have hd : (0:ℝ) < (drawGrid lo hi).den := by exact_mod_cast den_pos (powers lo hi).flatten
  unfold DrawGrid.unit
  push_cast
  positivity

theorem grid_sym_eq (lo hi : ℚ) (q : DrawIndex) (v : Fin 4 → ℕ) (hv : ∀ i, v i ≤ 10) :
    ((drawGrid lo hi).sym q v:ℝ) = ((drawGrid lo hi).unit:ℝ) *
      (symControl (fun _ => lo) (fun _ => hi) q v:ℝ) := by
  unfold DrawGrid.sym DrawGrid.unit symControl
  push_cast
  simp_rw [entry_eq lo hi _ _ (hv _),prod_mul_distrib]
  simp only [prod_const,card_univ,Fintype.card_fin]
  rw [←mul_sum]
  ring

end MMSFormal.MomentTwelve.Band
