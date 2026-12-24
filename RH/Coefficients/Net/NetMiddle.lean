module
public import RH.Coefficients.Net.NetRead
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net
open Paper Envelope Unified Panel Activation Gain Primes
open PriceDescent.Window (Family)
variable {Ω : Type*} {G : Filter Ω} {L B X : Type} [Field B] [Finite X] {t : ℝ}
variable {v : FinPlace ℚ} [Fact v.resPrime.val.Prime]
    (E : LocalData v.whole B v.resPrime.val)
    (U : Bose v.whole L X) (S : Sensors (𝓞 ℚ) L) (Y : S.I → Tent)
    {K : Subfield ℂ} [NumberField K] (Z : Kit K) (i : ℚ →+* K) [Fintype L]
    (row : Ω → Row K) (proj : Filter.map row G = plus Z)
    {a : ℝ}

theorem middle [CharZero B] {P H : AbsoluteValue B ℝ}
    (q : Book E U (signals S v X) S.masks (fun j => (Y j).mask))
    (hot : Family G P (id : Plane → Plane)) (cold : Family G H (id : Plane → Plane))
    (hotCal : hot.Calibrated) (coldCal : cold.Calibrated)
    (hs : E.Scalar t P H) (hc : IsNonarchimedean H)
    (cover : hot.Covers cold 0)
    (back : Returns Z i (cold.readout E.φ t hc (L:=L)) row proj t)
    (ha : 0 < a) (limit : q.account / a ≤ t) :
    Middle Z i S v t {S with tent := Y} row proj (hot.readout E.φ t hs.ultra) U a := by
  let N := fun j => (Y j).mask
  let z := signals S v X
  have read (j) : U.Read (z j) 0 := by
    rw [← Pair.pl_zero]
    exact .tap (.center _)
  have iq (x : v.whole) : H (E.φ x) ≤ 1 := by
    by_contra! h
    exact (Real.log_pos h).ne' (hs.cold_log _)
  let C : Tables G v.whole B L v.resPrime.val := {
    D := E, P := P, H := H, t := t, hs := hs
    hot := (hot.readout E.φ t hs.ultra)
    cold := (cold.readout E.φ t hc)
    lh := finite_lower hot E.φ hs.ultra hotCal hs.integral hs.pos L
    lc := finite_lower cold E.φ hc coldCal iq hs.pos L
    fh := finite_free hot E.φ hs.ultra hotCal hs.integral hs.pos L
    fc := finite_free cold E.φ hc coldCal iq hs.pos L }
  have cmp := Book.read (C:=C) q hot cold cover hc rfl rfl read S.neg
  have low := add_le_add_left (back (U.masks N z)) (value G (-bill N t))
  have c : q.account / t ≤ a := (div_le_iff₀ hs.pos).mpr ((div_le_iff₀' ha).mp limit)
  have fee := value_le (G:=G) c
  have trans := cmp.trans (add_le_add low fee)
  rw [add_assoc,←value_add] at trans
  simp only [measured,bill,finsum_eq_sum_of_fintype] at trans
  exact trans

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Net
end
