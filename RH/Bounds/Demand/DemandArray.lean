-- Modified for the binary proof. See NOTICE.
module
public import RH.Bounds.Demand.DemandSeats
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Perm
public import RH.Digits.Arithmetic.Width
public import RH.Digits.Labels.CenteredPrice
public import RH.Digits.Labels.Holds
public import RH.Geometry.Width.Generate

/-! Finite products of independent labels have the same limiting reference
    costs in every field. The direction used here is the upper estimate. -/

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Filter Topology Real
open scoped Classical
namespace Certified.Watch.Direct
open Kit
variable {K : Type} [Field K] {G : Filter (Obj K Plane → ℝ)} (rows : Table G)
include rows

lemma Table.prod {J : Type*} (s : Finset J) (y : J → Obj K Plane)
    (nz : ∀ i ∈ s, y i ≠ 0) :
    ∀ᶠ p in G, p (∏ i ∈ s, y i) = ∑ i ∈ s, p (y i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty,Finset.sum_empty] using rows.one
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at nz
    filter_upwards [rows.mul nz.1 (Finset.prod_ne_zero_iff.mpr nz.2),ih nz.2] with p h k
    rw [Finset.prod_insert hi,h,k,Finset.sum_insert hi]

variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {D E : Type} [Field D] [Finite E]

theorem batch (V : ∀ i, View Plane (A i)) :
    ∀ᶠ p in G, valueAt p (View.pi V) = ∑ i, valueAt p (V i) := by
  let U (i : I) := (V i).center
  let T (i : I) := (1:A i → K)
  let e (i) := seen (U i) (T i)
  have nz (i) (_ : i ∈ (Finset.univ : Finset I)) : e i ≠ 0 :=
    Raw.obj_ne.mpr (((V i).separates_center.expand_eq_zero _).not.mpr one_ne_zero)
  have h : (Layout.pi fun i => (U i).layout).view.comap
      (fun x i => (U i).encode (x i)) = View.pi U := by ext; simp
  filter_upwards [realize rows.toReading _ _ h (tpi T),rows.prod _ e nz] with p a b
  rw [View.push_tpi] at a
  have eq : tpi T = (1: (∀ i, A i) → K) := by ext; simp [T]
  unfold valueAt seat
  rw [View.center_pi,← eq,a,← Finset.sum_mul]
  change p _ * _ = (∑ i, p (e i)) * _
  rw [← b]
  let R := fun i => Raw.of (U i).layout ((U i).expand (T i))
  rw [show (∏ i, e i) = (Raw.pi R).obj from (Raw.pi_obj R).symm]
  rfl

end Certified.Watch.Direct
end
