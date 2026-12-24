module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Sharing.Lanes.PaperView
public import RH.Coefficients.Sectors.Basic

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
variable {K L X I : Type} [Field K] [Finite L] [Finite X] [Finite I]

/-- A reading at positive length from a nonzero sector. -/
abbrev LiveTest (A : Graded K L X I) :=
  {t : Σ _ : ℕ, Deg X I // 0 < t.1 ∧ A.sector t.1 t.2 ≠ 0}

def evaluation (A : Graded K L X I) (r : A.LiveTest) (p : Obj K Plane → ℝ) : ℝ :=
  (p (seen (A.sectorView r.val.1 r.val.2) (A.sector r.val.1 r.val.2)) +
    A.score r.val.2) / r.val.1

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
