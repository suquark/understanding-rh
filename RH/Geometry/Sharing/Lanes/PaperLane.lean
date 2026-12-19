module
public import RH.Geometry.Sharing.Lanes.PaperMaskDecode
public import RH.Bounds.PrimePowers.Readout.Amplify
import RH.Bounds.PrimePowers.Readout.Interpolate
import RH.Bounds.PrimePowers.Readout.Defs
import RH.Coefficients.Masks.Defs
import RH.Coefficients.Bose.Press
import RH.Coefficients.Bose.Shift
import RH.Coefficients.Sectors.Law
import RH.Bounds.PrimePowers.Readout.Read
import RH.Coefficients.Masks.Reindex
import RH.Coefficients.Masks.Read
import RH.Coefficients.Masks.Integrable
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

variable {R L : Type} [CommRing R] (r : Lane R L)
/-! ### Labels -/

abbrev batch_Target := Fin r.b.B → L × r.b.Z
abbrev batch_Source := r.batch_Target × r.b.C

def batch_out (l : r.batch_Target) (i : Fin r.b.B) := r.w (l i).1

def batch_lines (l : r.batch_Source) (i : Fin r.b.B) :=
  r.b.line (l.1 i).2 l.2 (r.batch_out l.1 i)

variable (V : View Plane L)

def batch_base : View Plane r.batch_Target := (V.prod ⊥).pow r.b.B

def batch_src : View Plane r.batch_Source :=
  (r.batch_base V).comap Prod.fst ⊔
    View.copy (-r.d • axis) Prod.snd ⊔
    View.copy (r.d • axis) Prod.snd ⊔
    View.copy r.s Prod.snd ⊔
    View.copy r.s r.batch_lines

lemma batch_tgt :
    r.batch_base V ⊔ View.copy r.s r.batch_out =
      ((V ⊔ View.copy r.s r.w).prod ⊥).pow r.b.B := by
  ext
  simp [batch_base, batch_out, funext_iff, forall_and]
  intro
  exact forall_comm

lemma batch_src_has :
    (r.batch_base V).comap Prod.fst ≤ r.batch_src V ∧
    (r.batch_src V).Has (-r.d • axis) Prod.snd ∧
    (r.batch_src V).Has (r.d • axis) Prod.snd ∧
    (r.batch_src V).Has r.s Prod.snd ∧
    (r.batch_src V).Has r.s r.batch_lines := by
  simp only [← View.copy_le_iff, ← sup_le_iff, ← sup_assoc]
  exact le_rfl

/-! ### Masks and prices at the stages of the construction -/

/-- Amplified masks and signals: batch_original sensors on the label component.
Also used on source via projection. -/
def batch_original : Fin r.b.B × r.S.I → Mask :=
  fun i => r.S.masks i.2

def batch_originalSignal : Fin r.b.B × r.S.I → r.batch_Target → R :=
  fun i l => r.S.z i.2 (l i.1).1

/-- Augment by catalyst masks on `Z`. -/
def batch_combined : Fin r.b.B × (r.S.I ⊕ r.Relevant) → Mask :=
  fun i => Sum.elim r.S.masks r.catalyst i.2

def batch_combinedSignal : Fin r.b.B × (r.S.I ⊕ r.Relevant) → r.batch_Target → R :=
  fun i l => Sum.elim
    (fun j => r.S.z j ∘ Prod.fst)
    (fun _ (p : L × r.b.Z) => (p.2 : R)) i.2 (l i.1)

lemma batch_combined_neg (i) : (r.batch_combined i).profile 0 < 0 := by
  rcases i with ⟨_, i|i⟩
  · exact r.S.neg i
  · exact r.catalyst_neg i

lemma batch_combined_read (i) :
    ((r.batch_src V).maskBose r.batch_original
      (fun j => r.batch_originalSignal j ∘ Prod.fst)).Read
      (Signal.C (r.batch_combinedSignal i ∘ Prod.fst)) (r.batch_combined i).profile := by
  have h := (r.batch_src V).applied_maskBose r.batch_original
    (fun j => r.batch_originalSignal j ∘ Prod.fst)
  rcases i with ⟨k, i|i⟩
  · exact (h (k, i)).read
  · obtain ⟨_, hn, hp, _, hl⟩ := r.batch_src_has V
    obtain ⟨⟨u,eq,htent⟩,small⟩ := r.checked i
    simp only [batch_combined,Sum.elim_inr,catalyst,← htent]
    rw [← htent] at small
    refine small.read_catalyst (s := r.s) (h (k, u)) (fun l => (l.2 : R))
      (z := fun l => (l.1 k).2) (hn.comp _) (hp.comp _) ?_
    intro x y h
    have hh := congrArg (fun a => ((a k : r.b.Z') : R)) (hl h)
    simpa [batch_originalSignal, eq, batch_lines, batch_out, Box.line] using hh

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Lane
end
