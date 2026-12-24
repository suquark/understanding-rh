-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Certificates.Tables.ReadCore
public import RH.Certificates.Tables.CodeGeometry
public import RH.Certificates.Commands.CodeCover
public import RH.Prices.Supply.Supply
public import RH.Prices.Supply.Registered
public import RH.Bounds.Demand.GridLaw
public import RH.Bounds.Replay.PeakBook
public import RH.Certificates.Unified.UnifiedForms
public import RH.Certificates.Unified.LogPages

/-! Both statements test the same list of linear forms. A prescribed
unit job is used below and a finite list of jobs above. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget
namespace Certified.RationalRead
variable {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K)

open Filter

def unitJob (s : Finset Nat.Primes) : Job where
  primes := s
  cell := ⟨1,0,Fin.elim0,Fin.elim0,fun _ => 1,
     ⟨fun _ _ _ => Subsingleton.elim ..,fun x _ => ⟨x,fun i => Fin.elim0 i⟩⟩⟩
  ok := by decide
  rate := 1
  rate_pos := by decide

end Certified.RationalRead
end
