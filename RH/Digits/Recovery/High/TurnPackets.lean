module
public import RH.Digits.Recovery.High.TurnBank
public import RH.Digits.Recovery.Geometry.ExactSlopes

/-! Enumerate each admissible first factor once per branch and every
retained triple once per branch. In the subtracted branch the first
factor keeps its sign. Both the second factor and the product change sign. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank
open Fan.PulseCode ExactSites

abbrev Factors (b m : ℕ) :=
  Bool × {x : Fan.Bin m // decide (x ∈ leftBins b m) = true}
abbrev Products (b m k : ℕ) :=
  Bool × {x : Fan.Bin m × Fan.Bin m × Fan.Bin m // decide (x ∈ triplets b k m) = true}

variable {b m k n : ℕ} {E : Type}

def factors (b m : ℕ) : DigitLabels.Labels (Factors b m) :=
  DigitOrder.bit.names.pair ((bins m).active _)

def products (b m k : ℕ) : DigitLabels.Labels (Products b m k) :=
  DigitOrder.bit.names.pair (((bins m).pair (pairs m)).active _)

def factorOf (x : Products b m k) : Factors b m :=
  (x.1,⟨x.2.val.1,by
    rw [decide_eq_true_iff]
    have ok := of_decide_eq_true x.2.property
    obtain ⟨i,hi,h⟩ := Finset.mem_biUnion.mp ok
    obtain ⟨j,_,h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨l,_,h⟩ := Finset.mem_image.mp h
    rw [← h]
    exact Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩)

def take (s : Bool) (a : Report m n Pairs) : Columns m n Pairs := cond s a.1 a.2
def signed (s : Bool) (x : ℤ) : ℤ := cond s x (-x)

def entries (b k : ℕ) (ctrl : E → Equiv.Perm (Fin n)) (v : E → Report m n Pairs) :
    Sheet (Factors b m) (Products b m k) E n where
  keys := factors b m
  tokens := products b m k
  key := factorOf
  x a l e := ((take a.1 (v e)).1 a.2.val l).1
  y a l e := signed a.1 ((take a.1 (v e)).2.1 a.2.val.2.1 l).1
  w a l e := signed a.1 ((take a.1 (v e)).2.2 (a.2.val.1,a.2.val.2.1) a.2.val.2.2 l).1
  perm a e := cond a.1 (ctrl e) (Equiv.refl _)
  xGrid a := wall b a.2.val
  leftQ a := (ends b a.2.val).1
  rightQ a := (ends b a.2.val).2
  yLoQ a := (ends b a.2.val.2.1).1
  yHiQ a := (ends b a.2.val.2.1).2
  wLoQ a := (ends b a.2.val.2.2).1
  wHiQ a := (ends b a.2.val.2.2).2

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank
end
