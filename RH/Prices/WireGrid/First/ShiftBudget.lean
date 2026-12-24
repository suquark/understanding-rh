module
public import RH.Prices.WireGrid.First.ShiftArms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Select the chain length before any positions are installed. All fees
in the finite chart are rational. A unit of the diameter is left unused. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence.Tensor Finset
namespace FiniteStock.Shifts

def roundUp (x : ℝ) : ℚ := ⌈x⌉

lemma roundUp_bounds (x : ℝ) :
    x ≤ (roundUp x : ℝ) ∧ (roundUp x : ℝ) < x + 1 := by
  unfold roundUp
  push_cast
  exact ⟨Int.le_ceil x,Int.ceil_lt_add_one x⟩

def charge (lam : ℚ) (x y : Plane) : ℚ := roundUp (dist x y) + lam

lemma charge_bounds (lam : ℚ) (x y : Plane) :
    dist x y + lam ≤ (charge lam x y : ℝ) ∧
    (charge lam x y : ℝ) < dist x y + lam + 1 := by
  rw [charge,Rat.cast_add]
  obtain ⟨lo,hi⟩ := roundUp_bounds (dist x y)
  constructor <;> linarith only [lo,hi]

def quote (η : ℚ) (d : ℝ) : ℚ :=
  (roundUp (d / ((η:ℝ)/2)) + 1) * (η/2)

lemma quote_bounds {η : ℚ} (he : 0 < η) (d : ℝ) :
    d + (η:ℝ)/2 ≤ (quote η d : ℝ) ∧ (quote η d : ℝ) ≤ d + η := by
  have e : 0 < (η:ℝ)/2 := half_pos (Rat.cast_pos.mpr he)
  obtain ⟨lo,hi⟩ := roundUp_bounds (d / ((η:ℝ)/2))
  have h := (div_le_iff₀ e).mp lo
  have k := (lt_div_iff₀ e).mp (sub_lt_iff_lt_add.mpr hi)
  unfold quote
  push_cast
  constructor <;> linarith only [h,k]

def span (a : ℕ) (D : ℝ) (lam η γ : ℚ) : ℕ :=
  ⌊max (((lam:ℝ)+1)/((η:ℝ)/2))
    (((a:ℝ)*(2*(lam:ℝ)+4)+2)/(D-γ))⌋₊ + 1

lemma span_bounds (a : ℕ) {D : ℝ} {lam η γ : ℚ} (he : 0 < η)
    (hg : (γ:ℝ) < D) :
    let n := span a D lam η γ
    (lam:ℝ)+1 ≤ ((n:ℝ)+1)*((η:ℝ)/2) ∧
    (a:ℝ)*(2*(lam:ℝ)+4)+2 ≤ ((n:ℝ)+1)*(D-γ) := by
  intro n
  have h : max (((lam:ℝ)+1)/((η:ℝ)/2))
      (((a:ℝ)*(2*(lam:ℝ)+4)+2)/(D-γ)) < (n:ℝ)+1 := by
    unfold n span
    push_cast
    exact (Nat.lt_floor_add_one _).trans (lt_add_one _)
  exact ⟨((div_lt_iff₀ (half_pos (Rat.cast_pos.mpr he))).mp
      ((le_max_left ..).trans_lt h)).le,
    ((div_lt_iff₀ (sub_pos.mpr hg)).mp ((le_max_right ..).trans_lt h)).le⟩

lemma quote_stretch {η lam : ℚ} {n : ℕ} (he : 0 < η)
    (hn : (lam:ℝ)+1 ≤ ((n:ℝ)+1)*((η:ℝ)/2)) (p v : Plane) :
    charge lam p (p+((n:ℝ)+1) • v) ≤ (n+1:ℚ)*quote η ‖v‖ := by
  have h := (charge_bounds lam p (p+((n:ℝ)+1) • v)).2
  rw [dist_comm,dist_self_add_left,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)] at h
  have q := mul_le_mul_of_nonneg_left (quote_bounds he ‖v‖).1
    (by positivity : 0 ≤ (n:ℝ)+1)
  apply Rat.cast_le (K:=ℝ) |>.mp
  push_cast
  linarith only [q,h,hn]

def allowance (lam : ℚ) (r : ℝ) : ℚ := roundUp (2*r) + 2*lam + 3

lemma allowance_bounds {lam : ℚ} {p q a b : Plane} {r : ℝ}
    (h : dist p a + dist q b ≤ 2*r+1) :
    charge lam p a + charge lam q b ≤ allowance lam r := by
  apply Rat.cast_le (K:=ℝ) |>.mp
  unfold allowance
  push_cast
  linarith only [(charge_bounds lam p a).2, (charge_bounds lam q b).2,
    (roundUp_bounds (2*r)).1,h]

variable {E : Type} [Fintype E]

def target (lam γ : ℚ) (n : ℕ) (r : E → ℝ) : ℚ :=
  max 1 ((n+1:ℚ)*γ + ∑ e, allowance lam (r e))

lemma budget [Nonempty E] {lam γ : ℚ} {n : ℕ} (d r far : E → ℝ)
    (room : (Fintype.card E:ℝ)*(2*(lam:ℝ)+4)+2 ≤
      ((n:ℝ)+1)*((∑ e, d e)-γ))
    (eq : ∀ e, far e = 2*r e + ((n:ℝ)+1)*d e)
    (large : ∀ e, 2 < far e) :
    (target lam γ n r : ℝ) + 1 < ∑ e, far e := by
  have arm (e : E) : (allowance lam (r e):ℝ) ≤
      far e - ((n:ℝ)+1)*d e + (2*(lam:ℝ)+4) := by
    unfold allowance
    push_cast
    linarith only [eq e,(roundUp_bounds (2*r e)).2]
  have tot := sum_le_sum (s:=univ) fun e _ => arm e
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,nsmul_eq_mul] at tot
  unfold target
  push_cast
  rw [←max_add_add_right,max_lt_iff]
  constructor
  · obtain ⟨e⟩ := ‹Nonempty E›
    have h : far e ≤ ∑ i, far i :=
      single_le_sum (f:=far) (fun i _ => le_trans (by norm_num) (large i).le) (mem_univ e)
    linarith only [large e,h]
  · linarith only [tot,room]

end FiniteStock.Shifts
end
