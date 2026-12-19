module
public import RH.Geometry.Sharing.Lanes.PaperJoint
public import RH.Prices.Views.Restrictions
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
namespace Certified.RationalRead.LocalBound.FiniteDemand
variable {K : Subfield ℂ} [NumberField K] (Z : Kit K)

variable {X Y : Type} [Finite X] [Finite Y] {V : View Plane X} {W : View Plane Y}

lemma qraw {L : Layout Plane X} {N : Layout Plane Y} {T : X → K} {U : Y → K}
    (h : L.Res T N U) :
    ∀ᶠ u in plus Z, u.H (Raw.of N U).obj ≤ u.H (Raw.of L T).obj :=
  qres Z (Obj.res_obj.mpr h)
lemma qires {T : X → K} {U : Y → K}
    (h : V.IRes ⊤ T W U) :
    ∀ᶠ u in plus Z, u.H (Watch.seen W U) ≤ u.H (Watch.seen V T) :=
  qraw Z (Layout.IRes.res h)

/-- Pull the observation values back to any layout which realizes them.
Both valuations must reference the same table. -/
lemma qrealize (L : Layout Plane Y) (f : X → Y)
    (h : L.view.comap f = V) (T : X → K) :
    ∀ᶠ u in plus Z, u.H (Watch.seen V T) = u.H (Raw.of L (View.push f T)).obj := by
  have lo := View.ires_to_expand (⊤ : Subring K) T L f h.ge
  have hi := View.ires_of_expand (⊤ : Subring K) T L f h.le
  filter_upwards [qraw Z lo.res,qraw Z hi.res]
    with u l r
  exact le_antisymm l r

lemma qequiv {T : X → K} {U : Y → K} (e : X ≃ Y) (h : W.comap e = V)
    (eq : ∀ x, T x = U (e x)) :
    ∀ᶠ u in plus Z, u.H (Watch.seen V T) = u.H (Watch.seen W U) := by
  have rev : V.comap e.symm = W := by rw [← h,View.comap_comap]; simp
  have hi := View.ires_equiv (⊤ : Subring K) e h.le (fun x => (eq x).symm)
  have lo := View.ires_equiv (⊤ : Subring K) e.symm rev.le (fun y => (eq _).trans
    (congrArg U (e.apply_symm_apply y)))
  filter_upwards [qires Z lo,
    qires Z hi] with u l r
  exact le_antisymm l r

lemma qrep (V : View Plane X) {T : X → K} (ht : Watch.seen V T ≠ 0) (n : ℕ) :
    ∀ᶠ u in plus Z, u.H (Watch.seen (V.pow n) (tpow T n)) = (n:ℝ)*u.H (Watch.seen V T) := by
  have h : (V.layout.pow n).view.comap (fun x i => V.encode (x i)) = V.pow n := by
    ext; simp [Layout.pow]
  filter_upwards [qrealize Z _ _ h (tpow T n),qpow Z ht n] with u a b
  unfold tpow at a
  rw [View.push_tpi] at a
  rw [a,←b,Watch.seen,←Raw.power_obj]
  rfl

end Certified.RationalRead.LocalBound.FiniteDemand
end
