module
public import RH.Geometry.Sharing.Bounds.PaperReader
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
variable {K : Subfield ℂ} [NumberField K] {L X I : Type} [Finite L] [Finite X] [Finite I]
  (Z : Kit K)
variable {L' Y J : Type} [Finite L'] [Finite Y] [Finite J]
  (a : Graded K L X I) (b : Graded K L' Y J)

open Panel

theorem reader_reindex (f : L ≃ L') (g : Deg X I ≃+ Deg Y J)
    (hl : a.label.center = b.label.center.comap f)
    (hg : a.degreeView = b.degreeView.comap g)
    (hcoeff : ∀ l d, a.coeff l d = b.coeff (f l) (g d))
    (hscore : ∀ d, a.score d = b.score (g d)) :
    a.reader Z = b.reader Z := by
  rw [reader_eq,reader_eq]
  exact (TrivialFamily.column Z).graded_reindex (trivAV_ultra K) a b f g hl hg hcoeff hscore
end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
