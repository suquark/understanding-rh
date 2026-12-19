module
public import RH.Digits.Corrections.Terminal.ClockOutput
public import RH.Digits.Corrections.Expansion.TurnIssue
public import RH.Digits.Corrections.Evaluate.LinkMaster
public import RH.Digits.Rows.RawRotate
import all RH.Digits.Corrections.Expansion.UpgradeOn

/-! A late addend is evaluated with two sizes. The width B belongs to
the whole arithmetic formula. The integer b belongs only to the pulse
at this digit j. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Terminal
open Resonance Primes Arithmetic DigitSum

def compiled (q m b j u n B : ℕ) [NeZero q] (e : Tree B (4*m*B))
    {X W : Type} (w : SeedBank.Run X W n) : Addend n :=
  let d := BitDeck.make q m B u (fun z => (z.val:ℤ)) w.sheet
  ⟨_,_, job q m b j (B^400) (2*m*B) w.sheet d e w.data⟩

def entry (q m b j u n B : ℕ) [NeZero q] (e : Tree B (4*m*B)) : Addend n :=
  let w := SeedBank.high q b (2*b^380) n q m
    (fun v => (Initial.index v,fun i => Initial.pairZ i v))
  compiled q m b j u n B e w

open NumberField
theorem late_margin {Q : DigitPrime ℚ} {sa : ScaleParams} {s : Scale Q.q sa}
    {d : Digit s} {U V : ℕ} (hq : 1000000 ≤ Q.q) (hV : Initial.height Q ≤ V)
    (h : (pulseCut ℚ Q.q U V:ℝ) ≤ d.R) : Real.exp (Q.C+2) ≤ d.R :=
  Upgrade.margin_from hq hV h

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Terminal
end
