module
public import RH.Prices.WireGrid.Data.WireSale
public import RH.Prices.Requests.StablePaper

/-! Lower exactly one cap. The other columns remain as input columns.
Their prices need not have slack. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice TensorHeight
open Filter Certified.Kit.LocalSheet
open scoped Classical
namespace WireCharge
variable {K : Type} [Field K] [NumberField K] [TensorHeight.Rows K]

def Single (Z : Certified.Kit K) :=
  ∀ (Q : Finset (Obj K Plane × ℚ)) (A : Obj K Plane) (r u : ℚ),
    0 < r → 1 ≤ u → A ≠ 0 →
    (∀ y ∈ WireTicket.realFees Q, y.1 ≠ 0) →
    WireTicket.Sale Q r A u →
    ∀ E : Finset (Obj K Plane × ℝ), (∀ z ∈ E, z.1 ≠ 0 ∧ ∃ m : ℕ, z.2 = (m:ℝ)) →
    ¬ Coupling.Compatible (Coupling.basic Z) (insert (A,(u:ℝ)) E) →
    ∀ᶠ p in Coupling.basic Z, Coupling.Holds E p →
      ¬∀ y ∈ WireTicket.realFees Q, p y.1 + 1/2 ≤ y.2

end WireCharge
end
