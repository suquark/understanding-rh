module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Wires.FireLaw
public import RH.Coefficients.Grading.FromGlobal
public import RH.Geometry.Sharing.Lanes.PaperParallel
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
open Graded Panel
variable {K : Subfield ℂ} [NumberField K] {R L : Type} [CommRing R] [Finite L]
    (Z : Kit K) (j : R →+* K) (t : ℝ)

theorem reader_fire {X : Type} [Finite X] (T : Bose R L X) :
    T.reader t Z j = T.fire (TrivialFamily.column Z) j t := by
  exact Graded.reader_eq Z _

theorem upper (ht : 0 < t) (L : Type) [Finite L] : Upper Z j t L := by
  intro X _ T A z g hr h0
  rw [reader_fire,reader_fire,value_add,← add_assoc]
  exact finite_upper (TrivialFamily.column Z) j (trivAV_ultra K) rfl
    (fun x => trivAV_le_one (j x)) ht T A hr h0

theorem lower (ht : 0 < t) {X : Type} [Finite X] (T : Bose R L X)
    (A : Mask) (z : Signal R L X) :
    T.reader t Z j + value (plus Z) (A.dummy t) ≤ (T.mask A z).reader t Z j := by
  rw [reader_fire,reader_fire]
  exact finite_lower (TrivialFamily.column Z) j (trivAV_ultra K) rfl
    (fun x => trivAV_le_one (j x)) ht L T A z

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Paper
end
