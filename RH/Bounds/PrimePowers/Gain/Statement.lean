-- Modified for the binary proof. See NOTICE.
module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Bounds.PrimePowers.Gain.Bend
public import RH.Tensor.Scalars.Defs

public import RH.Bounds.PrimePowers.Gain.Window
public import RH.Bounds.PrimePowers.Gain.Path
public import RH.Coefficients.Phase.Defs
public import RH.Bounds.PrimePowers.Sensors.Defs
public import RH.Bounds.PrimePowers.Low.Local
public import RH.Prices.Rules.Defs
public import RH.Digits.Arithmetic.Defs
public import RH.Analysis.Windows.Dirichlet

/-! A tag specifies the order, the local profile condition and its
positive margin. The column set collects the primes of all sampled
rows. The coefficient is zero at any missing entry. -/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

open Filter NumberField OAI.NumberTheory.Transcendence Tensor Arith Primes

/-- The requested coverage is fixed before changing any prices. -/
structure TagRequest where
  order : ℕ
  condition : PL → Prop
  margin : ℝ

/-- One common finite column set for all sampled rows, including repeated outputs. -/
def primeKeys {I : Type} [Fintype I] (selected : I → Finset Nat.Primes) : Finset Nat.Primes :=
  Finset.univ.biUnion selected

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
