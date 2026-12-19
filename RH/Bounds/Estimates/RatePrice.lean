module
public import RH.Bounds.Estimates.RateMask
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Each sensor charge is the sum of at most two terms.
All parameters in the numerical algorithm are rational or integral. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation PriceDescent Real
open ExactPrice.Offset
namespace ExactPrice.Temperatures

def charge (v : Height) (t : ℕ) (e : Term) : Approx :=
  multiply |e.1| (v.feeAt (e.2/t/|e.1|))

def accumulate {X : Type} (l : List X) (f : X → Approx) :=
  addAll l.attach (fun e => f e.val)

theorem accumulate_ok {X : Type} (l : List X) (f : X → Approx) (g : X → ℝ)
    (h : ∀ e ∈ l, Reads (f e) (g e)) :
    Reads (accumulate l f) (l.map g).sum := by
  have done := reads_sum l.attach (v:=fun e => g e.val) (a:=fun e => f e.val)
    (fun e => h e.val e.property)
  have eq : (l.attach.map fun e => g e.val) = l.map g := by simp
  rwa [eq] at done

def payment (v : Height) (t : ℕ) (p d : ℚ) (extra : Bool) :=
  accumulate (plan p d extra) (charge v t)

variable {v : Height} {s : Tent} (h : v.Matches s)
include h

theorem charge_ok {t : ℕ} (ht : (0:ℝ) < t) (e : Term) (hc : 0 < e.2) :
    Reads (charge v t e) (wireQuote t (pair s.row.b e)) := by
  have hn : ‖(pair s.row.b e).site‖ = ↑|e.1| := by
    simp only [pair,Line.pair_site,norm_smul,norm_axis,Real.norm_eq_abs,Rat.cast_abs,mul_one]
  rw [wireQuote,hn]
  by_cases z : e.1 = 0
  · intro k
    simp [charge,multiply,z,(Grid.rounding_spec k).1.le]
  have p : (0:ℚ) < e.2/t/|e.1| := by
    have pt : (0:ℚ) < t := by exact_mod_cast ht
    exact div_pos (div_pos hc pt) (abs_pos.mpr z)
  have go : Reads (v.feeAt (e.2/t/|e.1|)) (fee ((↑(e.2/t/|e.1|):ℝ)*s.row.b)) :=
    fun k => h.feeAt_ok k p
  have u := go.mul |e.1|
  unfold charge
  convert u using 1
  rw [fee,one_div,Real.log_inv]
  simp only [pair,Line.pair_b,Rat.cast_div,Rat.cast_natCast,neg_div,div_mul_eq_mul_div]

theorem pay {t : ℕ} (ht : (0:ℝ)<t) (p d : ℚ) (extra : Bool) :
    Reads (payment v t p d extra)
      (quoteList t ((plan p d extra).map (pair s.row.b))) := by
  rw [payment,quoteList,List.map_map]
  apply accumulate_ok
  exact fun e he => charge_ok h ht e (valid p d extra e he)

theorem payment_ok (a : Slopes s) (o : BranchOrder s) {t : ℕ} (ht : 0 < (t:ℝ))
    (extra : Bool) :
    Reads (payment v t (rise a o - a.row) (rise a o - 1/100) extra)
      ((mask s extra).dummy t) := by
  rw [amount a o h.toStraight ht]
  exact pay h ht _ _ extra

end ExactPrice.Temperatures
end
