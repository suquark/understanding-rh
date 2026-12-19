import RH.Digits.Corrections.Terminal.LinkAct
import RH.Digits.Corrections.Terminal.ClockChecked

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Terminal
open Fan.IntegerPad Arithmetic DigitLabels Resonance Primes NumberField Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Upgrade DigitSum Certified Certified.Watch PriceDescent.Window Filter Fan.PulseCode
variable {Ω : Type*} {G : Filter Ω} {F : Subfield ℂ}
variable [IntegralChart ℚ]
  {Q : DigitPrime ℚ} {sa : ScaleParams} {s : Scale Q.q sa} {n : ℕ}
  {J : Ice G (ZMod Q.q)}

theorem compiled_ok (Z : Kit F) (natural : NaturalDigits Q) {U V : ℕ}
    (hq : 1000000 ≤ Q.q) (hU : widthCoordCost ℚ ≤ U)
    (hV : Initial.height Q ≤ V) (t : Digit s) (ht : ¬ t.low)
    (hR : (pulseCut ℚ Q.q U V:ℝ) ≤ t.R)
    (b : Batch Q s (exponent+2) n)
    (field : (Fan.fieldCut ℚ U : ℝ) ≤ Realization.Q b.p)
    (scale : b.bank.M = t.R ^ 210)
    (seed : PairSeedOn Q (exponent+2) t b.base.view b.o J)
    (budget : Direct.WindowCost.extraCost Z J b.base.view (n * (3 / t.R)))
    (pads : ∀ᶠ u in G, J.center b.bits.freshPlus u = J.center b.bits.fresh u + charge b.bits.low)
    {X W : Type} (w : SeedBank.Run X W n) (sent : w.receipt b.base.view b.o b.bank)
    (spec : b.bits.Specified b.bank.xGrid)
    (e : Tree b.p.B b.p.k) (he : Arithmetic.Correct b.p e)
    (step : ReadStep Q J) (fee : DigitFee t n J) {size : ℕ} (num : (size:ℚ) = t.sizeQ) :
    (compiled Q.q s.m size t.j s.b n b.p.B e w).Covers Z Q (D (exponent+2)) t J := by
  let lift := fun z : ZMod Q.q => (z.val:ℤ)
  have ok : ∀ z, lift z = chartIntegral ℚ (Q.repOne z) := fun z =>
    (natural.pad z).symm.trans (read_integer _).symm
  let d := BitDeck.make Q.q b.p.m b.p.B s.b lift w.sheet
  obtain ⟨u,ix,iw,iy,v,hg,packet,bit⟩ := b.issue w sent spec lift ok
  have margin := seed_margin_explicit (exponent + 2) Q.C_pos.le (late_margin hq hV hR)
  obtain ⟨T,f,x,r,rows,digit,cheap⟩ := checked b w.sheet d packet bit hU field e he
    w.data hg natural Z t ht scale margin seed.height seed.balance budget pads num
  let i := indices b d ix iy
  let : Fintype (X × Fin n × d.Y × Fin b.p.B) := Fintype.ofEquiv _ i.symm
  exact Addend.of_reindexed r i (job Q.q s.m size t.j b.p.r b.p.d w.sheet d e w.data)
    rows digit cheap step fee

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Terminal
