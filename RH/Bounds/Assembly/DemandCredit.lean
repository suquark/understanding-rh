module
public import RH.Bounds.Assembly.DemandBudget
public import RH.Bounds.Estimates.RateAux
public import RH.Bounds.Pullback.PullRange
public import RH.Digits.Residues.Costs.ResidueAux
public import RH.Bounds.Assembly.DirectLower
import all RH.Bounds.Reading.ExactFinal
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows 
open Certified Certified.Watch Filter NumberField
open Certified.RationalRead.LocalBound.FiniteDemand
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
open Activation Activation.Extraction PriceDescent Window Panel
open Unified.Observation
attribute [local implicit_reducible] Bose.map

variable {K : Subfield ℂ} [NumberField K] {Z : Kit K}
    {j : 𝓞 ℚ →+* K} {p : ℕ} [Fact p.Prime] {ρ : 𝓞 ℚ →+* ZMod p}
    {Ω : Type*} {G : Filter Ω}

open Real Activation.Extraction.Lane ExactPrice.Pullback

variable {L : Type} (r : Lane (𝓞 ℚ) L)
    (a : ExactPrice.Offset.Auxiliary.DataOf r)
    (hs : r.s = finalSite)

open ExactPrice.FiniteSlopes.Secondary

include a hs in
theorem Paired.credit (D : Paired Z j ρ G) (w : ℚ ≃+* K)
    (H : r.Relevant → ExactPrice.Temperatures.Height)
    (hH : ∀ i, (H i).Matches (r.used.get i)) (T : ℕ) (ht : 0 < (T:ℝ))
    (c : ℚ) (large : roof r.S / (T:ℝ) ≤ c) (bound : D.local_credit r T) :
    ∀ d, (sweep r.b.Z (named a H) p (ExactPrice.Pullback.reserve p
      (List.map (fun x : r.b.Z => x.val.val.num) (letters r.b.Z).all) c) T d).Ready := by
  let z : r.b.Z → 𝓞 ℚ := Subtype.val
  let M := r.catalyst
  let x := fun _ : r.Relevant => z
  have fees := ExactPrice.Temperatures.extraMoves_ok a H hs hH (k:=T)
    (by exact_mod_cast ht)
  apply D.charge_sectors ⊥ M x T (a.fits H hs T) (w:=w)
    (moves (named a H) T) fees _
    (c := (c:ℝ)) (A:=fun _ => ‖r.s‖ * log (Nat.card (Set.range (fun z : r.b.Z => ρ z))))
    (reserve_ok p (letters r.b.Z) z ρ w hs c)
  exact Costs.mono bound large

end OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
end
