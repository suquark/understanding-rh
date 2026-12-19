module
public import RH.Digits.Residues.Rules.IndexScan

/-! A price on the whole plane, used to prove termination of a finite search. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Window Thermal.Witness
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room.Length
open RationalOnly Issue NumberField

open RationalRead

open Heat Topology Real
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

abbrev surface (p : ℕ) [Fact p.Prime] := Patch.closeRows (scans p) readAt

def family (p : ℕ) [Fact p.Prime] : Family (surface p) (trivAV (ZMod p)) (id : Plane → Plane) := by
  have rule : Local (surface p) Flat.width (trivAV (ZMod p)) Prod.snd :=
    Patch.local_rows _ _
      (fun x y {_} hd => (times x y).mono fun _ h => by rw [h,sub_self,abs_zero]; exact hd.le)
      (fun {_ _} law {_} hd => ((operations p).kernel law).mono fun _ h =>
        h.trans (le_add_of_nonneg_right hd.le))
      (fun {_ _ _ _} law {_} hd => add law hd)
  refine rule.calibrated (fun s _ => Width.nonnegative s) ?_
  intro x y A _ _ δ hd
  filter_upwards [Patch.over.eventually (crossing p x y A _ (half_pos hd)),
    Patch.close (half_pos hd)] with z h c
  have le := c (link (ZMod p) x y A)
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h).1,(abs_le.mp h).2,
    (abs_le.mp le).1,(abs_le.mp le).2]

end ExactPrice.Residue.Room.Length
end
