module
public import RH.Prices.Fractions.AffTests
public import RH.Prices.Transit.PayRows
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open Filter InsertRows FiniteStock
open scoped Classical Pointwise
namespace WireUpper
variable {K I : Type} [Field K] {V : Menu K I} {r : ℕ}
/-- Read the comparison using just the price rules for a single tensor
and its powers, independently of how the certificate was obtained. -/
lemma billed {X : Obj K I} {hx : X ≠ 0} (cert : Cert (Menu.single X hx ^ r) V)
    (B : Rows K I) : ∀ᶠ p in B.rows, (r:ℝ)*p X ≤ pay p V := by
  have eq : Menu.single X hx ^ r = Menu.single (X^r) (pow_ne_zero r hx) := by
    apply SetLike.coe_injective
    rw [Menu.coe_pow,Menu.coe_single,Menu.coe_single,Set.singleton_pow]
  rw [eq] at cert
  filter_upwards [B.laws.tx _ cert,B.laws.pow X r] with p hit pow
  obtain ⟨Y,m,h⟩ := hit
  exact pow.symm.trans_le (h.trans (le_pay p m))

end WireUpper
end
