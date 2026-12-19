module
public import RH.Digits.Residues.Survey.ResidueColumns

/-! For the numerical check only the residue reading of a printed array is needed. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue
open RationalOnly Issue RationalRead PriceDescent DigitLabels Offset.Columns NumberField
open PriceDescent.Window

namespace Rows
variable {X : Type} [Finite X] {m : ℕ} (a : Labels X) (read : Fin m → X → ℕ)
  (z : X → ℤ) (q : Fin m → Watch.Grid) (V : View Plane X)
  (sh : Offset.Columns.Shows read (Survey.site ∘ q) V)
  {p : ℕ} [Fact p.Prime] {l : Lift p} (e : l.code = code a read z q)

include sh e
theorem residue {Ω : Type*} {G : Filter Ω}
    (J : Family G (trivAV (ZMod p)) (id : Plane → Plane))
    (ρ : 𝓞 ℚ →+* ZMod p) (U : X → ZMod p) (re : U = fun x => (z x : ZMod p)) :
    ∀ᶠ u in G, J.val u l.name = J.real V.layout (V.expand U) u := by
  have eq := J.realize (trivAV_ultra _) _ _ (recover a read z (Survey.site ∘ q) V sh) U
  have same : modEntries p (code a read z q) = View.push (position a read) U := by
    rw [re,modulo]
  filter_upwards [eq] with v hv
  rw [← l.lower ρ,← J.on_live _ _ (l.nz ρ)]
  rw [l.reduce,e,same]
  change J.real (((cell a read z).base.map q).map Survey.site) _ _ = _
  erw [← Layout.map_comp]
  exact (congrArg (WithBot.unbotD 0) hv).symm

end Rows
end ExactPrice.Residue
end
