module
-- Modified for the binary proof of ordinary RH. See NOTICE and inventory/draft-changes.tsv.
public import RH.Coefficients.FiniteCuts.Splitting.Halves

/-! Initial labels and the table on which they are read. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose
open Transfer

/-- The index type X lists the available starting certificates. -/
structure Catalogue (R L X : Type) [CommRing R] where
  p : ℕ
  label : X → L → R
  tag : X → ℕ
  profile : X → PL

variable {R L X : Type} [CommRing R] {T : Catalogue R L X}

structure Receiver (T : Catalogue R L X) where
  M : Type
  vars : Type
  c : M → L
  U : Bose R M vars
  given : ∀ i, U.Tag T.p (T.tag i) (Signal.C (T.label i ∘ c)) (T.profile i)

def Receiver.extend (r : Receiver T) {W : Type} {B : Bose R r.M W} {e : r.vars → W}
    (h : r.U.Embeds B e) : Receiver T where
  M := r.M
  vars := W
  c := r.c
  U := B
  given i := by simpa only [Signal.rename_C] using h.tag (r.given i)

namespace Scene
abbrev Line := {d : ℝ // 0 < d}
def line {t : ℝ} (ht : 0 < t) (l : Line) : Cut :=
  ⟨!₂[1,0], t*l.val, mul_pos ht l.property⟩
end Scene

end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
