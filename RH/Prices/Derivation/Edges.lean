module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Height.Boundary
public import RH.Prices.Derivation.Grid
@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Checked
open TensorPrice Cube Panel
open scoped Classical
variable {K S : Type} [Field K] {A : Menu K S}

/-- Round the actual upper bound of each signed row just once. -/
def capRow (m : ℕ) (u : Panel.Row K S ℝ) : Panel.Row K S ℤ :=
  (u.1,u.2.1,⌈(m:ℝ) * u.2.2⌉)

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Checked
