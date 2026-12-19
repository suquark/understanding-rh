module
public import RH.Supplement.Certificates.Tables.SheetKernel
public import RH.Supplement.Certificates.Sheet.SheetRows

/-! The user names arrays, not the coordinate with largest p-adic
absolute value or the separate factors of a contraction. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open ExactPrice ExactPrice.Issue
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Issue

inductive Computation where
  | one
  | bounds (x : RawCode)
  | product (x y : RawCode)
  | scalar (x : RawCode) (c : ℚ)
  | matrix (x y : RawCode) (c : Slice.Matrix x y)
  | binary (x : RawCode) (z : Fin x.n → ℚ) (m : ℕ) (f : Fin m → Grid)

namespace Computation

def make (p : ℕ) : Computation → Option PrimeRule
  | .one => some .one
  | .bounds x => ((List.finRange x.n).find? (maximum p x.coeff)).map (.bounds x)
  | .product x y => some (.product x y)
  | .scalar x c => some (.scalar x c)
  | .matrix x y c =>
    if (Slice.extract x y c).entry = c then some (.kernel x y (Slice.extract x y c)) else none
  | .binary x z m f => some (.binary x z m f)

def checked (p : ℕ) (d : Computation) :=
  (make p d).filter fun r => r.check p

end Computation
end ExactPrice.Issue
end
