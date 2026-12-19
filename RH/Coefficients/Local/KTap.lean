module
public import RH.Coefficients.Local.KContract
public import RH.Bounds.PrimePowers.Balance.SectorTap
public import RH.Coefficients.Wires.FireExtra
import all RH.Coefficients.Phase.Tap
import RH.Coefficients.Bose.Split
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Filter Topology Real Graded Bose.Paper Panel PriceDescent.Window
open scoped Classical
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω}
    {v : AbsoluteValue K ℝ} (F : Family G v (id : Plane → Plane)) (hv : IsNonarchimedean v)
    {R L X : Type} [CommRing R] [Finite L] [Finite X]

namespace Bose
attribute [local implicit_reducible] addTap addTaps
include hv in
theorem fire_contract
    (T : Bose K L X) (a : Pair) (z : Signal K L X) (f : PowerSeries K)
    (t : ℝ) (w w' : BoseWeight K L X)
    (hz : ∀ l, PowerSeries.HasSubst (z l : MvPowerSeries X K))
    (hw : ∀ l, w' l = w l * PowerSeries.subst ↑(z l) f)
    (hc : ∀ j, Real.log (v (PowerSeries.coeff j f)) ≤ j * a.b / t) :
    F.graded (T.graded t w') ≤ F.graded ((T.addTap a z).graded t w) := by
  refine F.contract_window hv _ _ splitTap (fun d =>
    PowerSeries.coeff (splitTap d).2 f) ?_ le_rfl ?_ (fun e => Finset.range (e.1.degree+1)) ?_ ?_ ?_
  · refine View.Has.pure (s := a.site) (fun _ _ h => ?_)
    exact congrArg (fun j => PowerSeries.coeff j f) (h.2 (.inr ()) rfl)
  · exact fun _ _ _ h => ⟨h.1, fun i => h.2 (.inl i)⟩
  · intro l e
    simp only [AddEquiv.apply_symm_apply]
    exact (tap_window T a z f t w w' l (hz l) (hw l) e).1
  · intro l e j hj
    rw [(tap_window T a z f t w w' l (hz l) (hw l) e).2 j hj,zero_mul]
  · intro e j _
    rw [AddEquiv.apply_symm_apply]
    change T.score t e + Real.log (v (PowerSeries.coeff j f)) ≤
      (T.addTap a z).score t (splitTap.symm (e, j))
    rw [score_addTap]
    gcongr
    exact hc _

end Bose

variable [CharZero K] {p : ℕ} (D : LocalData R K p)
    (hi : ∀ x, v (D.φ x) ≤ 1) {t : ℝ} (ht : 0 < t)

include hi ht in
theorem PriceDescent.Window.Family.insert_phase :
    Comparison.Insert D t v (F.readout D.φ t hv (L:=L)) := by
  intro X _ T n w z a hz h0 hc
  have e : (T.addTap a z).Embeds T id :=
    (Bose.Embeds.refl T).addTaps (fun _ => by rw [Signal.rename_id]; exact hz)
  apply le_trans _ (Bose.fire_id F D.φ hv hi ht e w)
  let f (U : Bose K L X) := F.graded (U.graded t w)
  change F.graded ((T.map D.φ).graded t (w * D.atom n z)) ≤ f ((T.addTap a z).map D.φ)
  rw [Bose.map_addTap]
  exact Bose.fire_contract F hv _ _ _ (D.basis n) _ _ _ (D.hasSubst_image h0)
    (fun _ => rfl) hc

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
