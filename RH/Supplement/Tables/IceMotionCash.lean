module
public import RH.Supplement.Tables.IceMotion
import Mathlib.Tactic.Linarith

/-! Use the two movement requests on any successful common answer. -/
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

namespace Motion

variable (p : Nat.Primes) (a : Lift p.val) (u : Fin a.code.m → Certified.Watch.Grid)
    {w : Work} {e : Amount} {n : ℕ} {l : List Amount} {x : Reading → Amount}

theorem moved (q : ℚ) (mem : (⟨p,move a u q⟩ : Order) ∈ w.jobs)
    (ok : w.Successful e n l x) :
    let v := w.quote e x p
    |(v a).val - (v (place a u)).val| ≤ (q:ℝ) * Real.log a.code.n + e.val := by
  intro v
  have h := w.individual _ _ ok.groups (p:=p) (t:=move a u q) mem
  rw [move,Test.holds,Test.le_ok,Test.le_ok] at h
  simp only [Lin.eval,Lin.log,Amount.val_nat] at h
  change (v a).val - ((v (place a u)).val + (q:ℝ)*Real.log a.code.n) ≤ e.val ∧
    (v (place a u)).val - ((v a).val + (q:ℝ)*Real.log a.code.n) ≤ e.val at h
  exact abs_le.mpr ⟨by linarith only [h.2],by linarith only [h.1]⟩

theorem mixed (t : ℚ) (mem : (⟨p,blend a u t⟩ : Order) ∈ w.jobs)
    (ok : w.Successful e n l x) :
    let v := w.quote e x p
    (v (place a ((1-t) • a.code.site + t • u))).val ≤
      (1-(t:ℝ)) * (v a).val + (t:ℝ) * (v (place a u)).val + e.val := by
  intro v
  have h := w.individual _ _ ok.groups (p:=p) (t:=blend a u t) mem
  rw [blend,Test.le_ok] at h
  change (v (place a _)).val -
    (((1-t:ℚ):ℝ) * (v a).val + (t:ℝ) * (v (place a u)).val) ≤ e.val at h
  rwa [Rat.cast_sub,Rat.cast_one,sub_le_iff_le_add'] at h

end Motion
end ExactPrice.Residue.Room
end
