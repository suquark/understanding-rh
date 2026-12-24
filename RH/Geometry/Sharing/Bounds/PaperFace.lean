-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Geometry.Sharing.Bounds.PaperBranch
public import RH.Coefficients.Bose.Face
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open Graded Panel
variable {K : Subfield ℂ} [NumberField K] {R L X Y : Type} [CommRing R]

section
variable {F : Type} [Field F] (j : R →+* F)

/-- A homogeneous linear signal. -/
lemma plain_face_lin [Fintype Y] (l : L) (a : Y → R) {w : X → ℝ} {f : Y → X}
    {c : ℝ} (hf : ∀ y, w (f y) = c) :
    IsFace w c
      (Signal.atLabel j l (Signal.lin a (fun y => Signal.var (f y))))
      (Signal.atLabel j l (Signal.lin a (fun y => Signal.var (f y)))) := by
  rw [Signal.lin, map_sum]
  refine IsFace.sum fun y _ => ?_
  rw [Algebra.smul_def, map_mul, Signal.atLabel_var]
  change IsFace w c (Signal.atLabel j l (Signal.C (fun _ => a y)) * _) (Signal.atLabel j l (Signal.C _) * _)
  rw [Signal.atLabel_C, ← hf y, ← zero_add (w (f y))]
  exact (IsFace.const _ _).mul (IsFace.var _ _)

lemma plain_face_rename (l : L) {w : X → ℝ} {f : Y → X}
    (hf : ∀ y, w (f y) = 0) (z : Signal R L Y) :
    IsFace w 0 (Signal.atLabel j l (Signal.rename f z)) (Signal.atLabel j l (Signal.rename f z)) := by
  rw [Signal.atLabel_rename]
  exact .rename_zero hf _

section
variable (T : Bose R L X) (w : X → ℝ) (c : T.I → ℝ)
  (z : T.I → Signal R L X)
  (hz : ∀ l i, IsFace w (c i) (Signal.atLabel j l (T.tap i)) (Signal.atLabel j l (z i)))

include hz

/-- Tap faces are respected through to the entries of the graded array. -/
lemma plain_face (l : L) (d : Deg X T.I) :
    OnFace (Finsupp.weight w d.1 - Finsupp.weight c d.2)
      (T.plain j l d) (({ T with tap := z } : Bose R L X).plain j l d) := by
  let U := { T with tap := z }
  have hp (e : T.I →₀ ℕ) : IsFace w (Finsupp.weight c e)
      (Signal.atLabel j l (T.powers e)) (Signal.atLabel j l (U.powers e)) := by
    induction e using Finsupp.induction_linear with
    | zero =>
      rw [map_zero, powers_zero, powers_zero, map_one]
      exact .one _
    | add _ _ ie ie' =>
      rw [map_add, powers_add, powers_add, map_mul, map_mul]
      exact ie.mul ie'
    | single i n =>
      rw [Finsupp.weight_single, powers_single, powers_single, map_pow, map_pow]
      exact (hz l i).pow n
  exact hp _ _

end
end
end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
