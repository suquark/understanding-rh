module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Places.Projection.ResidueMetric
public import RH.Coefficients.Grading.SectorFamilyPower
public import RH.Geometry.Sharing.Lanes.PaperJointView
public import RH.Prices.Compatibility.HWire
public import RH.Prices.Compatibility.HPlus
public import RH.Prices.Station.TrialSize
import Mathlib.Tactic.Linarith

/-! On the ground field every nonzero scalar has trivial absolute value.
Regard the existing global column as a local family at this absolute value.
All the certificates below refer to the very same list of answers. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows PriceDescent
open Certified Certified.Watch OneTarget Filter Topology Real
open scoped Classical

namespace Certified.RationalRead.LocalBound.FiniteDemand
variable {K : Subfield ℂ} [NumberField K] (Z : Kit K)
namespace TrivialFamily

abbrev amount (u : Unified.Row K) (x : Live K Plane) := u.H x.val

theorem exact_rows : Window.Local (plus Z) Flat.width (trivAV K) amount where
  mul x y := qmul Z (nonZeroDivisors.ne_zero x.property) (nonZeroDivisors.ne_zero y.property)
  kernel := by
    rintro _ _ ⟨L,M,T,U,ht,hu,f,pure,_,eq⟩
    exact qraw Z ((Layout.res_iff L M T U).mpr ⟨f,pure,eq⟩)
  sum := by
    rintro _ _ _ _ ⟨s,hs,L,sub,T,U,nt,nu,ne⟩ δ hd
    exact (issued Z).eventually (trial_binary Z hs L sub T U ne hd)

theorem headers : Window.Headers (plus Z) amount := by
  intro s _ A _ _ δ hd
  have eq : Finset.univ.image (Subtype.val : s → Plane) = s := by ext; simp
  filter_upwards [(issued Z).eventually (trial_label Z (Subtype.val : s → Plane) A hd)] with p hp
  rw [eq] at hp
  exact sub_le_iff_le_add'.mp (abs_le.mp hp).2

def column : Window.Family (plus Z) (trivAV K) (id : Plane → Plane) := by
  refine (exact_rows Z).calibrated (fun s _ => Width.nonnegative s) (headers Z) ?_
  intro x y A _ _ δ hd
  have h := (requested_wire Z x y A).mono_left (plus_le Z)
  filter_upwards [Metric.tendsto_nhds.mp h δ hd] with u e
  rw [Real.dist_eq] at e
  exact e.le

theorem grade {L X I : Type} [Finite L] [Finite X] [Finite I] (A : Graded K L X I) :
    (column Z).grade A = fun a u => A.evaluation a u.H := by
  funext a u
  have h := Window.Family.sector_live A a.property.2
  simp only [Window.Family.grade, Window.Family.real,read_of _ h,WithBot.unbotD_coe]
  rfl

end TrivialFamily
end Certified.RationalRead.LocalBound.FiniteDemand
end
