module
-- Modified for the binary proof of ordinary RH. See NOTICE and inventory/draft-changes.tsv.
public import RH.Coefficients.FiniteCuts.Splitting.Scene

/-! The bound 13s/16 is independent of the receiver and the number of tests. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose

variable {R L X : Type} [CommRing R] {T : Catalogue R L X}
    {p a : ℕ} {f : L → R}

def Secured (T : Catalogue R L X) (p a : ℕ) (f : L → R)
    (s : Plane → ℝ) (K : Set ℝ) :=
  ∀ r : Receiver T, Can r.U (above (Signal.C (f ∘ r.c)) p a s K)

variable {K H : Set ℝ} {s : Plane → ℝ}

theorem Secured.merge (h : Secured T p a f s K) (k : Secured T p a f s H) :
    Secured T p a f s (K ∪ H) := by
  exact fun r => (h r).merge (k r)

theorem Secured.restrict (h : Secured T p a f s K) (sub : H ⊆ K) :
    Secured T p a f s H := by
  exact fun r => (h r).restrict sub

end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
