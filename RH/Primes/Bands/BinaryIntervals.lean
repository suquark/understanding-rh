import RH.Primes.Tests.BinaryEndMass
import RH.Primes.Bands.FrobAPI
import RH.Primes.Bands.Scale

/-! A printed band is the image of the rational endpoint table. -/
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Restart
abbrev Table := Finset (ℚ × ℚ)

def liftPair (i : ℚ × ℚ) : ℝ × ℝ := (i.1,i.2)

def Prints (D : Table) (A : Band) : Prop :=
  A.intervals = D.image liftPair

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Restart

/-! Each piece uses the endpoints of one complete failed gap,
already divided by X. The centre is the midpoint. The relative
radius β is chosen so that center * β is one eighth of the width.
The smaller read interval has radius center * β / 12. -/
noncomputable section
open Real
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

namespace Disk.Binary
namespace Sensor
abbrev Piece (B : Band) := ↥B.intervals

variable {B : Band}

def center (a : Piece B) : ℝ := (a.val.1+a.val.2)/2
def β (a : Piece B) : ℝ := (a.val.2-a.val.1)/(4*(a.val.2+a.val.1))
def lo (a : Piece B) : ℝ := center a * (1-β a)
def hi (a : Piece B) : ℝ := center a * (1+β a)
def keepL (a : Piece B) : ℝ := center a * (1-β a/12)
def keepR (a : Piece B) : ℝ := center a * (1+β a/12)

end Sensor
open Sensor

structure Initial (J t : ℕ) (L core initial : Band) : Prop where
  regular : RegularL (b t) (m J t) 2 L core
  range : ∀ a : Piece initial,
    1 / ((b t:ℝ) * X J t) ≤ lo a ∧ hi a ≤ (b t:ℝ) / X J t
  fixed : ∀ a : Piece initial, ∃ P : Finset Nat.Primes,
    (∀ x ∈ Set.Icc (lo a) (hi a), P ⊆ core.primes x) ∧
    (m J t:ℝ)*log 2 + 32*log (m J t) ≤ (m J t:ℝ)*(∑ p ∈ P, dLog p)
  card : initial.card ≤ m J t ^ 5

end Disk.Binary
end
