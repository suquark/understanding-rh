module
public import RH.Digits.Recovery.Low.TurnRows
public import RH.Digits.Recovery.Signals.CircuitDeck
public import RH.Digits.Recovery.Lower.Bank

/-! The high digit keeps leading coordinates of the last two products.
Its first list is shared by all triples with the same first bin.
All labels, packet permutations, and slope endpoints are finite data. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank
open NumberField

structure Sheet (X W E : Type) (n : ℕ) where
  keys : DigitLabels.Labels X
  tokens : DigitLabels.Labels W
  key : W → X
  x : X → Fin n → E → ℤ
  y : W → Fin n → E → ℤ
  w : W → Fin n → E → ℤ
  perm : W → E → Equiv.Perm (Fin n)
  xGrid : X → Finset ExactSites.Coord
  leftQ : X → ℚ
  rightQ : X → ℚ
  yLoQ : W → ℚ
  yHiQ : W → ℚ
  wLoQ : W → ℚ
  wHiQ : W → ℚ

variable {X W E F : Type} {n : ℕ}
  {K : Type} [Field K] [NumberField K] [IntegralChart K]

structure Sheet.Links (a : Sheet X W E n) (bank : SeedBank K n F)
    (u : F ≃ E) (i : X ≃ bank.X) (j : W ≃ bank.W) : Prop where
  key_eq : ∀ w, i (a.key w) = bank.key (j w)
  x_eq : ∀ x l e, a.x x l (u e) = chartIntegral K (bank.x (i x) l e)
  y_eq : ∀ w l e, a.y w l (u e) = chartIntegral K (bank.y (j w) l e)
  w_eq : ∀ w l e, a.w w l (u e) = chartIntegral K (bank.w (j w) l e)
  perm_eq : ∀ w e, a.perm w (u e) = bank.perm (j w) e
  grid_eq : ∀ x, a.xGrid x = bank.xGrid (i x)
  left_eq : ∀ x, a.leftQ x = bank.leftQ (i x)
  right_eq : ∀ x, a.rightQ x = bank.rightQ (i x)
  yLo_eq : ∀ w, a.yLoQ w = bank.yLoQ (j w)
  yHi_eq : ∀ w, a.yHiQ w = bank.yHiQ (j w)
  wLo_eq : ∀ w, a.wLoQ w = bank.wLoQ (j w)
  wHi_eq : ∀ w, a.wHiQ w = bank.wHiQ (j w)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank
end
