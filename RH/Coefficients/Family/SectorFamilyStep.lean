module
public import RH.Coefficients.Family.SectorFamilyTurn
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Certified Certified.Watch OneTarget Filter Topology Real NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
open Envelope Unified Panel
open PriceDescent.Window (Family)
open LocalData Graded Pressure.Exchange

variable {Ω : Type*} {G : Filter Ω} {R K L : Type} [CommRing R] [Field K]
variable {p : ℕ} {t : ℝ} {P H : AbsoluteValue K ℝ} {D : LocalData R K p}
    [CharZero K] [Fact p.Prime] {X ι : Type} [Finite X] [Finite ι]
open Comparison

/-- The inverse exchange returns a mask lower by n times the gain plus
the margin for rounding the factorial charges. Use this mask directly. -/
abbrev retMask (D : LocalData R K p) (t : ℝ) (F : SimpleMask) (n : ℕ) :=
  F.mask.shift (-(n * D.beta) - D.edge t)

def WRead.Send (hot : WRead G R K L) (D : LocalData R K p) (t : ℝ) : Prop :=
  ∀ {X ι : Type} [Finite X] [Finite ι] (T : Bose R L X) (w : BoseWeight K L X)
    (z : ι → Signal R L X) (F : ι → SimpleMask) (n : ι → ℕ) (i : ι),
    T.Read (z i) 0 →
      hot.family T w (fun k => (F k).mask) z ≤
      hot.family (turn D T (F i) (n i) 1) (D.phaseWeight (z i) w)
        (fun k : {k // k ≠ i} => (F k).mask)
        (fun k => Signal.rename Sum.inl (z k)) +
          value G (D.unitCost t + D.unitCost t / 2 * (16 / (F i).radius))

def WRead.Back (cold : WRead G R K L) (D : LocalData R K p) (t : ℝ) : Prop :=
  ∀ {X ι : Type} [Finite X] [Finite ι] (T : Bose R L X) (w : BoseWeight K L X)
    (z : ι → Signal R L X) (F : ι → SimpleMask) (n : ι → ℕ) (i : ι),
    T.Read (z i) 0 → n i ≤ p →
      cold.family (turn D T (F i) (n i) (D.fraction t)) (D.phaseWeight (z i) w)
        (fun k : {k // k ≠ i} => retMask D t (F k) (n k))
        (fun k => Signal.rename Sum.inl (z k)) ≤
      cold.family T w (fun k => retMask D t (F k) (n k)) z +
        value G (D.unitCost t / 2 * (16 / (F i).radius))
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end
