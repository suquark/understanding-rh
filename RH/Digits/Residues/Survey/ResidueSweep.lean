module
public import RH.Digits.Residues.Survey.ResidueBest
public import Mathlib.Data.Nat.Pairing

/-! One finite family at each cutoff. The shared prefix test is in ResidueJoint. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue
open RationalOnly Issue

structure Sweep (p : ℕ) where
  base : Lin Reading
  margin : Amount
  level : ℕ → List (Sample p)

end ExactPrice.Residue
end
