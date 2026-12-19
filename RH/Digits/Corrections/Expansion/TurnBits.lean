module
public import RH.Digits.Recovery.High.TurnBank
public import RH.Digits.Corrections.Expansion.Statement

/-! For each shared factor, lane, binary place and interval the new
coordinate is a residue modulo q. The previous label fixes the bits.
The new coordinates supply the pads independently. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
open NumberField OAI.NumberTheory.Transcendence.Tensor Primes

structure BitDeck (X E : Type) (n B : ℕ) where
  Y : Type
  Fresh : Type
  data : DigitLabels.Data Fresh
  bits : DigitLabels.Labels Y
  order : DigitOrder (X × Fin n × Y × Fin B)
  weight : Y → ℤ
  intervals : X × Fin n × Y × Fin B → IntervalTable
  bit : X → Fin n → Y → E × Fresh → ℤ
  pad : X × Fin n × Y × Fin B → E × Fresh → ℤ

variable {K : Type} [Field K] [NumberField K] [IntegralChart K]
  {Q : DigitPrime K} {p : Params} {C u n : ℕ}
  {X X' E F : Type} [Fintype X'] [Finite F]
  {V : View Plane F} {x : X' → Fin n → F → 𝓞 K} {U : X' → Cell}

structure BitDeck.Links (a : BitDeck X E n p.B) (b : Bits Q p C u V n x U)
    (u0 : F ≃ E) (ix : X ≃ X') (iy : a.Y ≃ b.Bit) (v : b.Fresh ≃ a.Fresh) : Prop where
  grid : Fan.IntegerPad.Displays a.data v b.fresh
  weight_eq : ∀ y, a.weight y = chartIntegral K (b.c (iy y))
  bit_eq : ∀ x l y e, a.bit x l y ((u0.prodCongr v) e) =
    chartIntegral K (b.bit (ix x) l (iy y) e)
  pad_eq : ∀ x l y i e, a.pad (x,l,y,i) ((u0.prodCongr v) e) =
    chartIntegral K (b.pad (ix x) l (iy y) i e)
  bands : ∀ x l y i, a.intervals (x,l,y,i) = b.bands (ix x,l,iy y,i)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
