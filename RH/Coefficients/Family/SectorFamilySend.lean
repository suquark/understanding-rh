module
public import RH.Coefficients.Family.SectorFamilyStep
import RH.Coefficients.Bose.TapPL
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
variable [Finite L]

theorem send (hot : Family G P (id : Plane → Plane)) (ha : D.Scalar t P H)
    (rad : TapRadius (hot.readout D.φ t ha.ultra (L:=L))) :
    (hot.readout D.φ t ha.ultra (L:=L)).Send D t := by
  intro X ι _ _ T w z F n i he
  have emb := T.embeds_masks (fun k : {k // k ≠ i} => (F k).mask) (fun k => z k)
  have hρ := (F i).positive
  let f (j : Option (F i).Y) := (j.elim (0 : Pair) (F i).row).pl
  have hball : ∀ x, ‖x‖ ≤ (F i).radius → (F i).head.pl x < finInf f x := by
    intro x hx
    rw [PL.finInf_apply, lt_finInf_iff]
    exact (F i).gap x hx
  have hz := emb.read he
  rw [WRead.peel _ _ _ _ _ i (F i).head (Equiv.refl Unit) (fun _ => rfl) (fun _ => inferInstanceAs (IsEmpty Empty)),
    ← WRead.swap_phase]
  let U := T.masks (fun k : {k // k ≠ i} => (F k).mask) (fun k => z k)
  refine (rad (a:=(F i).head) ?hz hρ hball
    (half_pos (D.unitCost_pos ha.pos)) _).trans ?fee
  case fee =>
    rw [value_add,←add_assoc]
    exact add_le_add_left (exchange_perturbed hot ha le_rfl U (F i).head (F i).row (n i) _ _) _
  have h₀ : finInf f ≤ 0 := by
    rw [← Pair.pl_zero]
    exact finInf_le f none
  refine (((U.embeds_addRows (F i).row).read hz).sub ?_).mono (le_inf h₀ le_rfl)
  apply Read.sum
  exact fun y _ => (Read.tap (.row _)).mono (finInf_le f (some y))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end
