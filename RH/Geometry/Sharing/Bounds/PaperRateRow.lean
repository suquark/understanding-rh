module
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

lemma test_ne (A : Graded K L X I) {n : ℕ} {d : Deg X I} :
    seen (A.sectorView n d) (A.sector n d) ≠ 0 ↔ A.sector n d ≠ 0 :=
  Raw.obj_ne.trans (not_congr ((A.sectorView_separates n d).expand_eq_zero _))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
