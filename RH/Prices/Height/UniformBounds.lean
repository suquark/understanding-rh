module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Height.Weights
public import RH.Tensor.Comparison.Menu
public import RH.Tensor.Cost.Labels

/-!
# Uniform bounds for powers of a family of tensors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor Filter
open scoped Classical Pointwise
variable {K S : Type} [Field K] [Finite S] [Nonempty S]
  {x : Obj K S}

/-- The same purchase is used at every height and precision.
Its cost per unit length is determined by m alone. -/
def Bought (V : Menu K S) (m : ℕ) (x : Obj K S) : Prop :=
  ∃ h : ℕ, CertifiedSpan (x^(h+1))
    ((V : Set (Obj K S))^(m*(h+1)) * {(coin K S)^h})

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

namespace OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Spool
open Tensor TensorPrice
variable {K T : Type} [Field K] [NumberField K] [Rows K]

/-- The tested power may depend on the chosen program.
It is fixed before the output table is assembled. -/
def printable [Fintype T] (P : Submonoid (GradedTensor K T)) (a : ℝ)
    {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (R : Raw K T) : Prop :=
  let := Fintype.ofFinite R.X
  ∃ x, ∃ u : Program x (n*a), u.accepted n P ∧
    u.fits R.lay R.val (longer (u.degree R.lay) hn hk)

end OAI.NumberTheory.Transcendence.Schanuel.TensorHeight.Spool
