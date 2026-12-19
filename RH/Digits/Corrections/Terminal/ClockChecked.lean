import RH.Digits.Corrections.Terminal.ClockRecord
import RH.Digits.Recovery.Low.TurnLowCheck
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Terminal
open Fan.IntegerPad Arithmetic DigitLabels Resonance Primes NumberField Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {X W E : Type} {n B k : ℕ}

variable [IntegralChart ℚ]
  {Q : DigitPrime ℚ} {sa : ScaleParams} {s : Scale Q.q sa} {C : ℕ}
  (b : Upgrade.Batch Q s C n) (a : SeedBank.Sheet X W E n) (d : BitDeck X E n b.p.B)
  {u : b.base.E ≃ E} {ix : X ≃ b.bank.X} {iw : W ≃ b.bank.W}
  {iy : d.Y ≃ b.bits.Bit} {v : b.bits.Fresh ≃ d.Fresh}
  (packet : a.Links b.bank u ix iw) (bit : d.Links b.bits u ix iy v)

variable {U : ℕ} (hU : widthCoordCost ℚ ≤ U)
  (field : (Fan.fieldCut ℚ U : ℝ) ≤ Realization.Q b.p)
  (e : Tree b.p.B b.p.k) (he : Arithmetic.Correct b.p e)
  (g : Data E) (hg : Displays g u b.base.view)

open Upgrade DigitSum Certified Certified.Watch PriceDescent.Window Filter Fan.PulseCode
variable {Ω : Type*} {G : Filter Ω} {J : Ice G (ZMod Q.q)} {F : Type} [Field F]

theorem written_ok {R I : Type} {V : View Plane R} {L : Band} {t : I → Low Q R}
    {y : Fin n → R → 𝓞 ℚ} {j : RowJob R I n} (row : Written L V t y j) :
    j.Matches L V t y := by
  refine ⟨row.listed,row.hull,row.height,row.digits,?_,?_,?_⟩
  · exact fun i z => (row.low i z).trans (read_integer _)
  · exact fun i z => (row.high i z).trans (read_integer _)
  · exact fun i z => (row.high i z).trans (read_integer _)

include packet bit hU field he hg in
theorem checked (natural : NaturalDigits Q) (Z : Kit F) (t : Digit s) (ht : ¬ t.low)
    (scale : b.bank.M = t.R ^ 210)
    (margin : Q.C + (Real.log t.R) ^ C + Real.log 2 ≤ (Real.log t.R) ^ (D C))
    (height : ∀ i e, WidthLE (b.o i e) ((Real.log t.R) ^ C))
    (h : DigitFee t n J → J.balance Q t b.base.view b.o (J.center b.base.view) (n * (3 / t.R)))
    (budget : Direct.WindowCost.extraCost Z J b.base.view (n * (3 / t.R)))
    (pads : ∀ᶠ u in G, J.center b.bits.freshPlus u = J.center b.bits.fresh u + charge b.bits.low)
    {size : ℕ} (num : (size:ℚ) = t.sizeQ) :
    let j := job Q.q s.m size t.j b.p.r b.p.d a d e g
    ∃ (T : State) (f : Hom b.start T) (x : T.E → b.bank.W → Fin n → 𝓞 ℚ)
        (r : T.E ≃ (table Q.q b.p.r a d e g).E),
      (j.pull r).Matches s.L T.view (b.lows f ∘ indices b d ix iy) (b.signal t f x) ∧
      FiniteDigit Q (D C) t T.view (b.lows f) (fun i => b.o i ∘ b.back f) (b.signal t f x) J ∧
      Direct.WindowCost.extraCost Z J T.view (n * (4 / t.R)) := by
  intro j
  have gamma : chartIntegral ℚ (Q.β b.p.r) = (Q.q:ℤ)^b.p.r :=
    (read_integer _).trans ((natural.beta _).trans (Nat.cast_pow ..))
  have factor : chartIntegral ℚ (Q.step t.j) = (Q.q:ℤ)^t.j :=
    (read_integer _).trans (NumericPulse.step natural _)
  obtain ⟨T,f,hf,z,good,out⟩ := execute b a d packet bit hU field e he g hg gamma t ht
  obtain ⟨r,printed⟩ := record b a d packet bit e g gamma t ht f z factor num scale out
  have grid := parallel g d.data hg bit.grid
  let u' := u.prodCongr v
  have list : Printed b.start.view :=
    ⟨⟨(g.prod d.data).labels.change u'.symm,(g.prod d.data).cols.map (Column.pull u')⟩,grid⟩
  exact ⟨T,f,combined b t z,r,written_ok printed,
    b.measured Z list t ht scale margin height h budget pads f hf _ good⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Terminal
