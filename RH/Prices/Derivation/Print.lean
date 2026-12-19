module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Derivation.Release
public import RH.Geometry.Grid.Plane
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
public import RH.Prices.Height.Family
public import RH.Tensor.Cost.Labels
public import RH.Prices.Derivation.Bands
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open Filter Topology GridApprox Book Schedule Tensor.Tropical.Units
open scoped Classical Pointwise
namespace Certified.Kit
variable {K S I : Type} [Field K] [Fintype S] [Fintype I] {B : Kit K}

def edgeQuery (K : Type) [Field K] (i j : I) : Menu K I :=
  Menu.single (Raw.edge K i j (Fin 2)).obj (Raw.edge_ne _ _ _ _)

open Numeric

/-- This is a proof that a finite table describes the requested comparisons.
The numerical search has no access to it. -/
structure Represents (B : Kit K) {m : ℕ} (t : Trial I m) (x : Fin m → Menu K I) : Prop where
  atom : ∀ i, Menu.Atom (x i)
  edges : ∀ i j, x (t.edge i j) = edgeQuery K i j
  products : ∀ p ∈ t.products, x p.2.2 = x p.1 * x p.2.1
  rules : ∀ p ∈ t.tests, (B.rules I).use (x p.1) (p.2.image x)

/-- A single finite set of exact comparisons with a tolerance on the edges. -/
def Printable (B : Kit K) (u : I → Site) (ε : ℚ) :=
  ∀ {m} (t : Trial I m) (x : Fin m → Menu K I), Represents B t x →
    ∃ y, t.close u ε y

end Certified.Kit
