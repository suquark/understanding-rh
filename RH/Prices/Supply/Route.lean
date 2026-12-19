module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Supply.Stable

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical
namespace Certified
variable {K S I J : Type} [Field K] {C : Rules K S}

/-- Each operation on a trial states exactly which finite set of
alternatives is permitted. -/
structure Kit (K : Type) [Field K] where
  rules : ∀ (I : Type) [Fintype I], Ruleset K I
  maps : ∀ {I S : Type} [Fintype I] [Fintype S] (f : I → S) {x t},
    (rules I).use x t → (rules S).use (Menu.map f x) (t.image (Menu.map f))
  sums : ∀ (S : Type) [Fintype S] {X I : Type} [Finite X] [Finite I]
    (L : Layout S X) (t : Bool → X → K) (g : I → S), L.supp ⊆ Set.range g →
    ∀ z : (Raw.of L (∑ j, t j)).obj ≠ 0,
    (rules S).use (Menu.single (Raw.of L (∑ j, t j)).obj z) (atoms (summands L t g z))

end Certified
