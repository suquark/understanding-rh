import RH.Bounds.Assembly.DemandPocket
import RH.Bounds.Reading.CoverSector
import RH.Prices.Station.TrialMap
import RH.Bounds.Demand.DemandConvex

/-! The first table is priced at the original rational row of the same
pair. Its price in bits is already the row's h. Converting to natural
units recovers H on the centered raw array without a correction term. -/

noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
open Certified Certified.Watch Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open Thermal.Witness

namespace UniformDigits.BinaryBalance

variable {Ω : Type*} {G : Filter Ω} {K : Subfield ℂ} [NumberField K]
  {Z : Kit K} {j : 𝓞 ℚ →+* K} {ρ : 𝓞 ℚ →+* ZMod 2} (D : Paired Z j ρ G)

theorem direct : Direct.Table (G.map (fun u => (D.old u).h)) := by
  have send : Tendsto D.old G (plus Z) := D.recover.le
  have h : G.map (fun u => (D.old u).h) ≤ trial Z := (issued Z).comp send
  have table := Direct.trial_table Z
  exact {
    res := fun r => (table.res r).filter_mono h
    mul := fun a b => (table.mul a b).filter_mono h
    wire := by
      intro a b X _ _ δ e
      exact (table.wire a b X e).filter_mono h
    expose := by
      intro E X _ _ _ V T x s t hs hx nz δ pos
      exact (table.expose V T x s t hs hx nz pos).filter_mono h
    label := by
      intro I _ _ t X _ _ δ e
      exact (table.label t X e).filter_mono h
    mix := by
      intro I _ x f g a b ha hb c δ e
      exact (table.mix x f g ha hb c e).filter_mono h }

end UniformDigits.BinaryBalance
