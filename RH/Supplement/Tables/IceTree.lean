module
public import RH.Supplement.Tables.IceCash
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Finite binary addition in one table. The width charge and
rounding loss grow with tree depth. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Window Thermal.Witness
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room
open RationalOnly Issue NumberField

open PriceDescent.Named RationalRead

namespace Add

variable (p : Nat.Primes) (c : RawCode) (d : ℕ)

/-- Each leaf is an integer array. Its index records the choices of
left or right branch, starting at the root. -/
abbrev Leaves (m : ℕ) := (Fin m → Bool) → Fin c.n → ℤ

def side {m : ℕ} (T : Leaves c (m+1)) (b : Bool) : Leaves c m :=
  fun i => T (Fin.cons b i)

theorem split_sum {m : ℕ} (T : Leaves c (m+1)) :
    (∑ i, T i) = (∑ i, side c T true i) + (∑ i, side c T false i) := by
  let v := Fin.consEquiv (fun _ : Fin (m+1) => Bool)
  rw [← Equiv.sum_comp v T,Fintype.sum_prod_type,Fintype.sum_bool]
  rfl

def tree : (m : ℕ) → Leaves c m → List Order
  | 0,_ => []
  | m+1,T =>
    let left := side c T true
    let right := side c T false
    order p c (∑ i, left i) (∑ i, right i) d ::
      (tree m left ++ tree m right)

theorem valid_tree (m : ℕ) (T : Leaves c m) :
    ∀ o ∈ tree p c d m T, Work.trueFor o.1 o.2 := by
  induction m with
  | zero => simp [tree]
  | succ m ih =>
    intro o h
    rw [tree,List.mem_cons,List.mem_append] at h
    rcases h with rfl | hl | hr
    · exact issued p c _ _ d
    · exact ih _ o hl
    · exact ih _ o hr

theorem cost_tree {w : Work} {n : ℕ} {l : List Amount} {x : Reading → Amount}
    (ok : w.Successful (PriceDescent.Grid.rounding (2*d+1)) n l x)
    (C : ℝ) (m : ℕ) (T : Leaves c m)
    (included : ∀ o ∈ tree p c d m T, o ∈ w.jobs)
    (cap : ∀ i, (quote p c (w.quote (PriceDescent.Grid.rounding (2*d+1)) x p) (T i)).val ≤ C) :
    let v := w.quote (PriceDescent.Grid.rounding (2*d+1)) x p
    (quote p c v (∑ i, T i)).val ≤ C + m *
      (Flat.width (RationalRead.sites (points c)) * Real.log 2 + Real.log 2 / (d+1)) := by
  let v := w.quote (PriceDescent.Grid.rounding (2*d+1)) x p
  induction m with
  | zero =>
    have e : ∑ i, T i = T (fun _ => false) := Fintype.sum_eq_single _ (fun j h =>
      False.elim (h (Subsingleton.elim ..)))
    simpa only [e,Nat.cast_zero,zero_mul,add_zero] using cap (fun _ => false)
  | succ m ih =>
    rw [tree] at included
    let left := side c T true
    let right := side c T false
    have hl := ih left (fun o ho => included o
      (List.mem_cons_of_mem _ (List.mem_append_left _ ho))) (fun i => cap _)
    have hr := ih right (fun o ho => included o
      (List.mem_cons_of_mem _ (List.mem_append_right _ ho))) (fun i => cap _)
    have add := observed p c (∑ i, left i) (∑ i, right i)
      (included _ (List.mem_cons_self ..)) ok
    rw [split_sum,Nat.cast_succ]
    exact add.le.trans ((add_le_add_left (add_le_add_left (max_le hl hr) _) _).trans
      (le_of_eq (by ring)))

end Add
end ExactPrice.Residue.Room
end
