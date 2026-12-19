module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Supply.Route
public import RH.Geometry.Grid.FitTable
public import RH.Prices.Local.ApproxChart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Log
public import RH.Prices.Supply.Supply
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Cube
open Filter Topology Set OneTarget
open scoped Classical
namespace Certified
variable {K S J : Type} {I : Type*} [Field K] {C : Rules K S}

namespace Kit
variable {B : Kit K}
/-- Number the sites before optimizing. The numbering is retained as data,
so no equivariance of the optimizing vector is needed. -/
abbrev Slot (P : Finset Plane) := Fin (Fintype.card ↥P)
abbrev Listing (P : Finset Plane) := Slot P ≃ ↥P

variable {P : Finset Plane}

def seat (e : Listing P) (i : Slot P) := (e i).val
def lookupAt (e : Listing P) (zero : (0:Plane) ∈ P) := e.symm ∘ OneTarget.onto P zero

lemma seat_fixed (e : Listing P) (zero : (0:Plane) ∈ P) {x : Plane} (h : x ∈ P) :
    seat e (lookupAt e zero x) = x := by
  simp only [seat,lookupAt,Function.comp_apply,Equiv.apply_symm_apply,OneTarget.fixed zero h]

lemma seat_keep (e : Listing P) (zero : (0:Plane) ∈ P) (x : Obj K Plane) (h : x.supp ⊆ P) :
    Obj.map (seat e) (Obj.map (lookupAt e zero) x) = x := by
  have eq : Set.EqOn (seat e ∘ lookupAt e zero) id x.supp := fun _ g => seat_fixed e zero (h g)
  rw [Obj.map_map,Obj.map_congr eq,Obj.map_id]

end Kit
end Certified
