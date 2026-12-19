module
public import RH.Digits.Recovery.High.TurnPackets
public import RH.Digits.Recovery.Geometry.ExactCorner

/-! Re-split each shared factor once for each lane. Compute both columns
and retain the representative. Pull the other columns back along the
projection to the preceding list of points. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open Fan.IntegerPad ExactSites DigitLabels

def Fan.fourSites (m : ℚ) : Finset Coord :=
  let x : Coord := ![1,0]
  let y : Coord := ![0,-1]
  let d := 2*m^10
  {d • x, -(d • x), d • y, -(d • y)}

def Fan.shared (a m : ℚ) (L : Finset Coord) : Pass ℤ ℤ :=
  Pass.write (fun d u => gate d u a L (Fan.fourSites m)) Prod.fst

namespace Resonance.SeedBank.Sheet

variable {X W E : Type} {n : ℕ} (a : Sheet X W E n)

def nextGrid (B : ℚ) (x : X) : Finset Coord :=
  corners (a.leftQ x) (a.rightQ x) B (a.xGrid x)

def splitAll (B M : ℚ) (d : Data E) : Output E (X × Fin n → ℤ) :=
  Pass.ordered (a.keys.pair (Labels.fin n))
    (fun k => Fan.shared B M (a.nextGrid B k.1)) d (fun e k => a.x k.1 k.2 e)

def update (B : ℚ) (o : Output E (X × Fin n → ℤ)) : Sheet X W o.E n where
  keys := a.keys
  tokens := a.tokens
  key := a.key
  x i j e := o.value e (i,j)
  y i j := a.y i j ∘ o.old
  w i j := a.w i j ∘ o.old
  perm i := a.perm i ∘ o.old
  xGrid := a.nextGrid B
  leftQ := a.leftQ
  rightQ := a.rightQ
  yLoQ := a.yLoQ
  yHiQ := a.yHiQ
  wLoQ := a.wLoQ
  wHiQ := a.wHiQ

end Resonance.SeedBank.Sheet
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
