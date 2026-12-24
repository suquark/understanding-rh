module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Places.Extension.PrimeBase
public import RH.Tensor.Layout.CountableOrder
public import RH.Prices.Program.IntegralMass
public import RH.Prices.Rules.Basic
public import RH.Prices.Rules.Soft
public import RH.Tensor.Scalars.Value
public import RH.Prices.Rules.Defs
public import RH.Tensor.Cost.Tensor
public import RH.Prices.Joint.Cost
public import RH.Prices.Height.Spec
public import RH.Geometry.Grid.Geodesic
public import RH.Tensor.Layout.Geometry
public import RH.Tensor.Layout.Defs
public import RH.Tensor.Cost.Sums
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor
variable {K : Type} [Field K]

public lemma wire_ne_zero (X : Type) [Finite X] [Nonempty X] :
    wire X K ≠ 0 :=
  Schanuel.TensorPrice.Raw.obj_ne.mp (Schanuel.TensorPrice.Raw.edge_ne K () () X)

end OAI.NumberTheory.ExtendedRiemannHypothesis

@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope

open OAI.NumberTheory.Transcendence Tensor Arith
open Filter Topology

variable {K : Type} [Field K] [NumberField K]

namespace Setting

variable {X Y : Type} [Finite X] [Finite Y]

open Radial Schanuel.TensorPrice

/-- The largest reading of a nonzero entry, with zero for the all-zero table.
Use a finite maximum, so even an empty index set is allowed. -/
private def depth {S : Type} (v : FinPlace K) : Obj K S → ℤ :=
  Quotient.lift (fun r => by
    let := Fintype.ofFinite r.X
    exact WithZero.log (Finset.univ.sup (fun x => v.reading (r.val x)))) (by
    intro r s h
    let := Fintype.ofFinite r.X
    let := Fintype.ofFinite s.X
    apply congrArg WithZero.log
    rcases h with ⟨e,_,hv⟩|⟨z,z'⟩
    · apply le_antisymm
      · refine Finset.sup_le fun i _ => ?_
        rw [hv]
        exact Finset.le_sup (f := fun x => v.reading (s.val x)) (Finset.mem_univ (e i))
      · refine Finset.sup_le fun j _ => ?_
        obtain ⟨i,rfl⟩ := e.surjective j
        rw [← hv]
        exact Finset.le_sup (f := fun x => v.reading (r.val x)) (Finset.mem_univ i)
    · apply le_antisymm <;> refine Finset.sup_le fun _ _ => ?_ <;>
        simp only [z,z', Pi.zero_apply, map_zero] <;> exact zero_le)

end Setting
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope
