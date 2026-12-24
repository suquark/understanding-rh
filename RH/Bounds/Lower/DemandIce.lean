module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Bounds.Upper.ChillFull
public import RH.Digits.Residues.Access.DemandHom
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window
open Filter Real
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Envelope
open scoped Classical
variable {k S : Type} [Field k] {v : AbsoluteValue k ℝ}
    {W : Finset S → ℝ} {Ω : Type*} {G : Filter Ω}
    {F : Ω → Live k S → ℝ}

/-- A single finite request at a time. The field is given the trivial absolute value. -/
structure Ice (G : Filter Ω) (k : Type) [Field k] extends Family G (trivAV k) (id : Plane → Plane) where
  calibrated : toFamily.Calibrated
  width_eq : toFamily.width = Flat.width
  closed : Patch.Settled G val

namespace Ice
variable (b : Ice G k) {Y : Type} [Finite Y]

lemma flat_local : Local G Flat.width (trivAV k) b.val := by
  rw [← b.width_eq]
  exact b.exact

lemma nn (x) : ∀ᶠ u in G, 0 ≤ b.val u x := b.flat_local.nonneg x

lemma channel (a c : Plane) (A : Type) [Finite A] [Nonempty A] :
    ∀ᶠ u in G, b.val u (link k a c A) = dist a c * log (Nat.card A) :=
  b.closed.coe _ _ (fun δ hd => by
    simpa only [show b.length = fun _ => dist from b.calibrated] using b.channelNear a c A δ hd)

end Ice

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window


namespace Certified.RationalRead.LocalBound.FiniteDemand.Visit.Sheet
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent Window NumberField
variable {K : Subfield ℂ} [NumberField K] {p : ℕ} [Fact p.Prime] (b : Sheet K p)

def residue : Ice b.lock (ZMod p) where
  toFamily := b.family
  calibrated := rfl
  width_eq := rfl
  closed := Patch.settled _ _

end Certified.RationalRead.LocalBound.FiniteDemand.Visit.Sheet
end
