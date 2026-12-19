module
public import RH.Digits.Residues.Rules.IndexGate
public import RH.Digits.Recovery.Signals.LabelFresh
public import RH.Digits.Recovery.Geometry.ExactPulse
public import RH.Geometry.Reflection.Pages.Presentation

/-! Use the order of the original finite lists to number the letters of each diagonal table. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Window Thermal.Witness
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room.Length
open RationalOnly Issue NumberField

open RationalRead

open DigitLabels

def orderedSites (S : Finset Grid) : DigitOrder S :=
  letI : LinearOrder Grid := LinearOrder.lift' DigitLabels.pack DigitLabels.pack.injective
  ⟨S.card,(S.orderIsoOfFin rfl).toEquiv⟩

def inc (S : Finset Grid) : DigitOrder (Option S) :=
  let e := orderedSites S
  ⟨e.n+1,(finSuccEquiv _).trans (Equiv.optionCongr e.enum)⟩

variable (q : ℕ) [Fact q.Prime] (n : ℕ)
/-- The first coordinate is the most significant digit. -/
def words : DigitOrder (Fin n → ZMod q) :=
  ⟨q^n,finFunctionFinEquiv.symm.trans
    (Equiv.arrowCongr Fin.revPerm (ZMod.finEquiv q).toEquiv)⟩

def perms (n : ℕ) : DigitOrder (Equiv.Perm (Fin n)) :=
  Labels.permutationOrder n

structure CopySet (A : Type) where
  r : ℕ
  sites : Fin r → Grid
  letters : DigitOrder A

namespace CopySet
variable {A : Type} (V : CopySet A)
def table := RawLabel.label V.sites V.letters.n

def permute {I : Type} (e : Fin V.r ≃ I) : Fin V.table.n ≃ (I → A) :=
  (@finFunctionFinEquiv V.letters.n V.r).symm.trans (Equiv.arrowCongr e V.letters.enum)

def decode (j : Fin V.table.n) := V.permute (Equiv.refl _) j

theorem decode_ok {I : Type} (e : Fin V.r ≃ I) (j : Fin V.table.n) (i : Fin V.r) :
    V.permute e j (e i) = V.decode j i := by
  change V.letters.enum (RawLabel.assignment (k:=V.letters.n) (m:=V.r) j (e.symm (e i))) = V.letters.enum (RawLabel.assignment (k:=V.letters.n) (m:=V.r) j i)
  rw [Equiv.symm_apply_apply]

theorem colors {I : Type} (e : Fin V.r ≃ I) (f : I → Plane)
    (h : ∀ i, Survey.site (V.sites i) = f (e i)) (a : Plane)
    (i j : Fin V.table.n) (same : ∀ s : Grid, Survey.site s = a →
      ∀ l, V.table.site l = s → V.table.color l i = V.table.color l j) :
    (Layout.shared f A).rel a (V.permute e i) (V.permute e j) := by
  intro r hr
  obtain ⟨l,rfl⟩ := e.surjective r
  have eq : RawLabel.assignment (k:=V.letters.n) (m:=V.r) i l = RawLabel.assignment (k:=V.letters.n) (m:=V.r) j l :=
    Fin.ext (same _ ((h l).trans hr.symm) _ rfl)
  rw [decode_ok,decode_ok]
  exact congrArg V.letters.enum eq

end CopySet

end ExactPrice.Residue.Room.Length
end
