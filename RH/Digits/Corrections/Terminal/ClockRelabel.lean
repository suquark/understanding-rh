module
public import RH.Digits.Corrections.Terminal.ClockInput

@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Terminal
open Fan.IntegerPad Arithmetic DigitLabels Resonance Primes NumberField Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {X W E : Type} {n B k : ℕ}

variable {K : Type} [Field K] [NumberField K] [IntegralChart K]
  {Q : DigitPrime K} {sa : ScaleParams} {s : Scale Q.q sa} {C : ℕ}
  (b : Upgrade.Batch Q s C n) (a : SeedBank.Sheet X W E n) (d : BitDeck X E n b.p.B)
  {u : b.base.E ≃ E} {ix : X ≃ b.bank.X} {iw : W ≃ b.bank.W}
  {iy : d.Y ≃ b.bits.Bit} {v : b.bits.Fresh ≃ d.Fresh}
  (packet : a.Links b.bank u ix iw) (bit : d.Links b.bits u ix iy v)

def positions (iw : W ≃ b.bank.W) (iy : d.Y ≃ b.bits.Bit) :
    (W × Fin n × d.Y) ≃ b.Entry :=
  iw.prodCongr ((Equiv.refl _).prodCongr iy)

def indices (ix : X ≃ b.bank.X) (iy : d.Y ≃ b.bits.Bit) :
    (X × Fin n × d.Y × Fin b.p.B) ≃ (b.bank.X × Fin n × b.bits.Bit × Fin b.p.B) :=
  ix.prodCongr ((Equiv.refl _).prodCongr (iy.prodCongr (Equiv.refl _)))

include packet in
theorem axes_ok (w : W) : axes a w = b.axes (iw w) := by
  unfold axes Upgrade.Batch.axes
  rw [packet.right_eq,packet.key_eq,packet.yLo_eq,packet.wLo_eq,packet.wHi_eq]

include packet bit in
theorem initial_ok (gamma : chartIntegral K (Q.β b.p.r) = (Q.q:ℤ)^b.p.r)
    (z : b.start.E) (i : W × Fin n × d.Y) :
    initial Q.q b.p.r a d ((u.prodCongr v) z) i =
      b.sensor z (positions b d iw iy i) := by
  rcases i with ⟨w,l,y⟩
  refine Prod.ext ?_ (packet.y_eq w l z.1)
  funext t
  cases t with
  | bit =>
    change d.bit (a.key w) l y _ = _
    rw [bit.bit_eq, packet.key_eq]
    rfl
  | pad i =>
    change d.pad (a.key w,l,y,i) _ = _
    rw [bit.pad_eq, packet.key_eq]
    rfl
  | low i =>
    change (Q.q:ℤ)^b.p.r * d.bit (a.key w) l y _ + d.pad (a.key w,l,y,i) _ =
      chartIntegral K (Q.β b.p.r * b.bits.bit (b.bank.key (iw w)) l (iy y) z +
        b.bits.pad (b.bank.key (iw w)) l (iy y) i z)
    rw [bit.bit_eq,bit.pad_eq,packet.key_eq,map_add,map_mul,gamma]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Terminal
end
