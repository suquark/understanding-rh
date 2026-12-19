module
public import RH.Coefficients.Payments.SectorFixed
public import RH.Coefficients.Local.KPair
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
open Envelope Unified Panel

variable {Ω : Type*} {G : Filter Ω} {R L : Type} [CommRing R]

open Pressure.Exchange Activation Gain Primes
variable {B : Type} [Field B] {v : FinPlace ℚ} [Fact v.resPrime.val.Prime]
    (D : LocalData v.whole B v.resPrime.val)
    {X : Type} [Finite X] (U : Bose v.whole L X)
    (T : Sensors (𝓞 ℚ) L) (Y : T.I → Tent)

variable {K : Subfield ℂ} [NumberField K] (Z : Kit K) (i : ℚ →+* K) [Fintype L]
    (C : Readout G v.whole L)
    (row : Ω → Row K) (proj : Filter.map row G = plus Z)
    {a t : ℝ}

def Returns (t : ℝ) : Prop :=
  ∀ {X : Type} [Finite X] (T : Bose v.whole L X),
    C.run T ≤ pull row proj (T.reader t Z (i.comp v.whole.subtype))

open PriceDescent.Window (Family)

/-- Supply both readings from the same family of rational rows.
The last transfer uses only the unweighted cold reading. -/
theorem middle_of_fixed [CharZero B] {P H : AbsoluteValue B ℝ} (q : Plans D U T Y)
    (hot : Family G P (id : Plane → Plane)) (cold : Family G H (id : Plane → Plane))
    (hs : D.Scalar t P H) (hc : IsNonarchimedean H)
    (cover : hot.Covers cold (D.fraction t))
    (back : Returns Z i (cold.readout D.φ t hc (L:=L)).plain row proj t)
    (ha : 0 < a) (limit : (D.c * LocalData.account q / a)^2 ≤ t) :
    Middle Z i T v t {T with tent := Y} row proj (hot.readout D.φ t hs.ultra).plain U a := by
  let N := fun i => (Y i).mask
  let z := Signals T v X
  have read (j) : U.Read (z j) 0 := by
    rw [← Pair.pl_zero]
    exact .tap (.center _)
  have cmp := read_sheets (LocalData.PanelPair.rules hot cold hs hc hs.cold_integral cover)
    (send hot hs (finite_tap hot D.φ hs.ultra hs.integral hs.pos L))
    (Bose.Paper.back cold hs hc (finite_tap cold D.φ hc hs.cold_integral hs.pos L))
    (finite_free hot D.φ hs.ultra hs.integral hs.pos L) U T.masks N z read (fun j => T.neg j) q
  have low := add_le_add_left (back (U.masks N z)) (value G (-bill N t))
  have fee := value_le (G:=G) (ready_fee D _ ha hs.pos limit)
  have trans := cmp.trans (add_le_add low fee)
  rw [add_assoc,←value_add] at trans
  simp only [measured,bill,finsum_eq_sum_of_fintype] at trans
  exact trans

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end
