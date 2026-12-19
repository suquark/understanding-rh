module
public import RH.Digits.Residues.Rules.IndexProduct
public import RH.Bounds.Cold.IceWidth
public import RH.Certificates.Moves.RawLabel

/-! The diagonal table on k letters has a 1 on constant assignments.
Use the same ordering in the residue field and on the original table. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Window
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room
open RationalOnly Issue NumberField

open PriceDescent RationalRead RawLabel

namespace Diagonal
variable {m : ℕ} (p : ℕ) [Fact p.Prime] (u : Fin m → Grid) (k : ℕ) [NeZero k]

theorem nonzero (m : ℕ) : RawLabel.values (ZMod p) m k ≠ 0 := by
  intro h
  have bad := congrFun h (finFunctionFinEquiv (fun _ => (0 : Fin k)))
  simp [RawLabel.values,assignment] at bad

def labelColumn : PrimeTable p :=
  column (label u k) (RawLabel.values (ZMod p) m k) (nonzero p k m)

abbrev points := marks u

theorem identifies {I A : Type} [Finite I] [Finite A] (f : I → Plane)
    (h : Fin m ≃ I) (v : Fin k ≃ A) (hu : ∀ i, Survey.site (u i) = f (h i)) :
    (labelColumn p u k).name.val = (Raw.label (ZMod p) f A).obj := by
  rw [labelColumn,column_ok (label u k) (RawLabel.values (ZMod p) m k) (nonzero p k m)]
  exact RawLabel.realize (ZMod p) u f h v hu

theorem identifies_set (hu : Function.Injective u) :
    (labelColumn p u k).name =
      Ice.header (ZMod p) ((points u).image Survey.site) (Fin k) :=
  Subtype.ext (identifies p u k _ (siteList u hu) (Equiv.refl _) (fun _ => rfl))

theorem identifies_edge (u : Fin 2 → Grid) {A : Type} [Finite A] [Nonempty A]
    (v : Fin k ≃ A) :
    (labelColumn p u k).name = link (ZMod p) (Survey.site (u 0)) (Survey.site (u 1)) A := by
  apply Subtype.ext
  change _ = (Raw.edge (ZMod p) _ _ A).obj
  rw [Raw.edge_label]
  apply identifies _ _ _ _ RawLabel.ends v
  intro i
  fin_cases i <;> rfl

end Diagonal
end ExactPrice.Residue.Room
end
