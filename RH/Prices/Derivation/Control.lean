module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Derivation.Print

/-! Control of the unused slots. A separate upper bound as input to the
numerical search is unnecessary. Edges suffice. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open Filter Topology GridApprox Book Schedule Tensor.Tropical.Units
open scoped Classical Pointwise
namespace Certified.Kit
variable {K S : Type} {X : Type*} [Field K] [Fintype S]

/-- Compare an object with one of the permitted alternatives on each row.
Only the tested comparisons need to hold, and they can hold on different tails. -/
structure Local (B : Kit K) (F : Filter X) (a : X → Obj K S → ℝ) : Prop where
  zero : ∀ᶠ n in F, a n 0 = 0
  pos : ∀ i, ∀ᶠ n in F, 0 ≤ a n i
  mul : ∀ {x y}, x ≠ 0 → y ≠ 0 → ∀ᶠ n in F, a n (x*y) = a n x + a n y
  trade : ∀ {x} (hx : x ≠ 0) (t : Finset (Menu K S)), (∀ j ∈ t, Menu.Atom j) →
    (B.rules S).use (Menu.single x hx) t →
    ∀ᶠ n in F, ∃ j ∈ t, ∃ y ∈ j, a n x ≤ a n y

end Certified.Kit
end
