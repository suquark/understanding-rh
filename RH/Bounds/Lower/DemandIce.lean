module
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
  closed : Patch.Settled G val

namespace Ice
variable (b : Ice G k) {Y : Type} [Finite Y]

lemma nn (x) : ∀ᶠ u in G, 0 ≤ b.val u x := b.exact.nonneg x

lemma channel (a c : Plane) (A : Type) [Finite A] [Nonempty A] :
    ∀ᶠ u in G, b.val u (link k a c A) = dist a c * log (Nat.card A) :=
  b.closed.coe _ _ (b.channelNear a c A)

end Ice

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window


namespace Certified.RationalRead.LocalBound.FiniteDemand.Visit.Sheet
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent Window NumberField
variable {K : Subfield ℂ} [NumberField K] {p : ℕ} [Fact p.Prime] (b : Sheet K p)

def residue : Ice b.lock (ZMod p) where
  toFamily := b.family
  closed := Patch.settled _ _

end Certified.RationalRead.LocalBound.FiniteDemand.Visit.Sheet
end
