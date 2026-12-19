module
public import RH.Geometry.Reflection.Length.MirrorStamp
public import Mathlib.Data.Fintype.Perm
public import RH.Digits.Recovery.Geometry.Mirror

/-! Quote the reflected triangle and the permutation cost on the same sheet. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Window Thermal.Witness
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room.Length
open RationalOnly Issue NumberField

open RationalRead

open Reflection.Mirror Resonance ExactSites
namespace Budget

/-- Only the endpoints enter each table, even when the width is
that of a triangle. All charges are made in the prime field. -/
def endsS (b : ℚ) : Fin 2 → Grid := ![0,![8*b^6000,0]]

def triangleSites (b : ℚ) : Fin 3 → Grid :=
  let w := b^5000
  ![![-1,-1],![-w*b^120,-w],![w,w]]

def charge (q : ℕ) [Fact q.Prime] (x y : Grid) (k : ℕ) [NeZero k] : Lin (PrimeTable q) :=
  .var (Diagonal.labelColumn q ![x,y] k)

/-- Half the sum of the three edge readings. -/
def triangle (q : ℕ) [Fact q.Prime] (x y z : Grid) : Lin (PrimeTable q) :=
  .mul (1/2) (.plus (.plus (charge q x y q) (charge q y z q)) (charge q z x q))

/-- Sum log k for k = 1,...,n. No diagonal column on n! symbols is printed. -/
def permutations (q : ℕ) [Fact q.Prime] (s : Fin 2 → Grid) : ℕ → Lin (PrimeTable q)
  | 0 => .zero
  | n+1 => .plus (charge q (s 0) (s 1) (n+1)) (permutations q s n)

def bid (q : ℕ) [Fact q.Prime] (n : ℕ) (b : ℚ) : Lin (PrimeTable q) :=
  let v := triangleSites b
  .plus (.mul n ((triangle q (v 0) (v 1) (v 2)).minus (.mul (1/b^120) (.log q))))
    (permutations q (endsS b) n)

noncomputable section
open scoped Classical
open Topology Real
variable {q : ℕ} {u : Params q} {b : ℚ}

def target (u : Params q) (n : ℕ) :=
  mirrorPrice q n u.Ssites u.T u.W (1/u.T)

def reserve (u : Params q) (n : ℕ) :=
  mirrorPrice q n u.Ssites u.T u.W (3/(4*u.T))

end
end Budget
end ExactPrice.Residue.Room.Length
end
