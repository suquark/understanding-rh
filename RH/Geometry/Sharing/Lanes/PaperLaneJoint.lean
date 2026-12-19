module
public import RH.Geometry.Sharing.Lanes.PaperLabels
public import RH.Geometry.Sharing.Lanes.PaperLaneDecode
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

open Panel

def batch_raw (U : View Plane r.batch_Source) :=
  measured Z j t U r.batch_original (fun i => r.batch_originalSignal i ∘ Prod.fst)

def batch_full :=
  measured Z j t (r.batch_src V) r.batch_combined
    (fun i => r.batch_combinedSignal i ∘ Prod.fst)

def batch_final :=
  measured Z j t (r.batch_base V ⊔ View.copy r.s r.batch_out)
    r.batch_combined r.batch_combinedSignal

def batch_cost := indexWidth r.d r.s * log r.b.C.card / r.b.B + ‖r.s‖ * log r.b.Z'.card

lemma batch_joint_index :
    r.batch_raw Z j t ((r.batch_base V).prod (View.copies (indexSites r.d r.s) id)) ≤
      r.b.B • measured Z j t V r.S.masks r.S.z +
        value (plus Z) (indexWidth r.d r.s * log r.b.C.card) := by
  have paid := measured_labels (L':=r.b.C) Z j t (r.batch_base V) r.batch_original
    r.batch_originalSignal (indexSites r.d r.s)
  rw [Nat.card_eq_fintype_card,Fintype.card_coe] at paid
  refine paid.trans (add_le_add ?_ le_rfl)
  have rep := measured_pow Z j t (V.prod (⊥ : View Plane r.b.Z)) r.S.masks
    (fun i => r.S.z i ∘ Prod.fst) r.b.pos
  refine le_trans (le_of_eq rep) ?_
  exact nsmul_le_nsmul_right (measured_free (L':=r.b.Z) Z j t V r.S.masks r.S.z) _

theorem batch_joint_src :
    r.batch_raw Z j t (r.batch_src V) ≤
    r.b.B • (measured Z j t V r.S.masks r.S.z + value (plus Z) r.batch_cost) := by
  let U := (r.batch_base V).prod (View.copies (indexSites r.d r.s) (id : r.b.C → r.b.C))
  have he : r.batch_src V = U ⊔ View.copy r.s r.batch_lines := by
    ext
    simp [batch_src,U,indexSites]
    tauto
  rw [he]
  refine (measured_copy Z j t U r.batch_original
    (fun i => r.batch_originalSignal i ∘ Prod.fst) r.s r.batch_lines).trans ?_
  refine (add_le_add (r.batch_joint_index Z j t V) le_rfl).trans ?_
  rw [add_assoc,←value_add,smul_add,nsmul_value]
  apply add_le_add le_rfl
  apply value_le
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
    Nat.cast_pow,log_pow,batch_cost,mul_add,mul_div_cancel₀ _ (by exact_mod_cast r.b.pos.ne')]
  exact le_of_eq (by ring)

theorem batch_final_eq :
    r.batch_final Z j t V =
      r.b.B • (measured Z j t (V ⊔ View.copy r.s r.w) r.S.masks r.S.z +
        measured Z j t (⊥ : View Plane r.b.Z) r.catalyst (fun _ z => (z:𝓞 ℚ))) := by
  rw [batch_final,batch_tgt,←measured_prod]
  exact measured_pow _ _ _ _ (Sum.elim r.S.masks r.catalyst) _ r.b.pos

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Lane
end
