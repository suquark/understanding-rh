module
public import RH.Geometry.Sharing.Lanes.PaperLane
import RH.Bounds.PrimePowers.Readout.Interpolate
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
open NumberField
open Thermal.Witness
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Lane
variable {K : Subfield ℂ} [NumberField K] {L : Type} [Finite L]
  (r : Lane (𝓞 ℚ) L) (Z : Kit K) (j : 𝓞 ℚ →+* K) (t : ℝ) (V : View Plane L)

theorem batch_interpolate (hi : Function.Injective j) :
    Costs (plus Z) (rate j (r.batch_base V ⊔ View.copy r.s r.batch_out)
       r.batch_combined r.batch_combinedSignal t)
      (rate j (r.batch_src V) r.batch_combined (fun i => r.batch_combinedSignal i ∘ Prod.fst) t) 0 := by
  classical
  -- Translate the interpolation identity to the coefficient field.
  let D := decodeGrid (I := Fin r.b.B)
    (fun w : r.b.W => j w) (fun c : r.b.C => j c)
  have hD := decodeGrid_eq (I := Fin r.b.B)
    (f := fun w : r.b.W => j w) (hi.comp Subtype.val_injective)
    (s := fun c : r.b.C => j c) (hi.comp Subtype.val_injective)
    (fun c h => r.b.zero_notMem_C (by
      have hc : (c : 𝓞 ℚ) = 0 := hi (h.trans (map_zero _).symm)
      rw [← hc]; exact c.2))
    (by simpa using r.b.card)
  obtain ⟨h, _, _, hc, hl⟩ := r.batch_src_has V
  refine Thermal.Witness.decode Z j t _ _ _ _ _ _ h (fun _ => 1)
    (fun l => D l.2 (fun i => j (r.batch_lines l i))) ?_ ?_
  · intro _ _ k
    simp only [hc k, hl k]
  · intro l k
    have hj := hD (r.batch_out l) (fun i => j (l i).2) k
    split_ifs at hj ⊢ <;> simpa [batch_lines, Box.line] using hj

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Lane
end
