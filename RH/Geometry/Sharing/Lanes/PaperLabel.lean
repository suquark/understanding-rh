-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Geometry.Sharing.Lanes.PaperWidth
public import RH.Geometry.Sharing.Bounds.PaperStep
public import RH.Geometry.Sharing.Powers.CoarseTransfer

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real
open scoped Classical
namespace Certified.Watch
variable {K : Type} [Field K] (Z : Kit K)

namespace Width
open Flat.Cap
variable (A : Type) [Finite A] [Nonempty A]

omit [Nonempty A] in
lemma blank {I : Type} [Finite I] (f : I → Plane) (h : ∀ l : I → A, ∀ i j, l i = l j) :
    ∀ᶠ p in trial Z, p (Raw.label K f A).obj = 0 := by
  refine trial_pure Z (Raw.label K f A) ?_
  refine ((Layout.shared f A).pure_const (1:K)).congr ?_
  intro l
  change 1 = shared _ _ K l
  rw [shared,ite_eq_left (h l)]
end Width

theorem trial_label {I : Type} [Fintype I] (f : I → Plane) (A : Type) [Finite A]
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p in trial Z, |p (Raw.label K f A).obj * log 2 -
      Flat.width (Finset.univ.image f) * log (Nat.card A)| ≤ ε := by
  rcases isEmpty_or_nonempty I with empty|full
  · filter_upwards [Width.blank Z A f (fun _ i => isEmptyElim i)] with p e
    simpa [e,Flat.Cap.empty_width] using he.le
  rcases isEmpty_or_nonempty A with empty|live
  · filter_upwards [Width.blank Z A f (fun l i => isEmptyElim (l i))] with p e
    simpa [e] using he.le
  have ne := Finset.univ_nonempty.image f
  have gain : Width.Gain (trial Z) A :=
    Width.gain_of_exposure (Width.trial_exposure Z) A
  filter_upwards [Width.upper A (Width.trial_reading Z) gain _ ne he,Width.lower A (Width.trial_reading Z) gain _ ne he,trial_rename Z (A:=A) f]
    with p hi lo eq
  rw [eq,abs_le]
  constructor <;> linarith only [hi,lo]

end Certified.Watch
end
