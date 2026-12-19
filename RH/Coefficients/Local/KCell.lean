module
public import RH.Coefficients.Local.KPush
import all RH.Coefficients.Phase.Separate
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open Filter Topology Real Graded Bose.Paper Panel PriceDescent.Window
open scoped Classical
variable {K : Type} [Field K] {Ω : Type*} {G : Filter Ω}
    {v : AbsoluteValue K ℝ} (F : Family G v (id : Plane → Plane)) (hv : IsNonarchimedean v)
    {R L X : Type} [CommRing R] [Finite L] [Finite X]

namespace LocalData
open PairedTranslation
local notation "U" => Signal.var (Sum.inr false)
local notation "V" => Signal.var (Sum.inr true)
local notation "ι" => Signal.rename Sum.inl
variable [CharZero K] {p : ℕ} {D : LocalData R K p}
    (hi : ∀ x, v (D.φ x) ≤ 1) {T : Bose R L X} {t : ℝ}
    {w : BoseWeight K L X} {x y : Signal R L X} {A J B : Pair}
  (hx : x.Vanishes) (hy : y.Vanishes)
  (hA : T.Taps x A)
  (hJ : T.Taps x J)
  (hB : T.Taps y B)

include hx hy hA hJ hB hi in
lemma cell (ht : 0 < t) :
    (F.readout D.φ t hv).run (T.paired A J B) (D.pairedWeight (w * D.atom false (x * y))) =
      (F.readout D.φ t hv).run (T.paired A J B) (D.separated w x y) := by
  have hu : (U : Signal R L (X ⊕ Bool)).Vanishes := .var _
  have vv : (V : Signal R L (X ⊕ Bool)).Vanishes := .var _
  have huv := vv.mul_left (-U)
  have hxv := vv.mul_left (ι x)
  have hyu := hu.mul_left (ι y)
  have hxy := (hx.rename (Sum.inl : X → X ⊕ Bool)).mul_right (ι y)
  let z : Bool → Signal R L X := fun i => cond i (-y) (-x)
  have hz (i) : (z i).Vanishes := by cases i; exact hx.neg; exact hy.neg
  unfold separated pairedWeight
  rw [map_mul, D.rename_atom false (hx.mul_right y), map_mul]
  simp only [mul_assoc]
  rw [← D.atom_add false hxy huv, ← D.atom_add false hxv hyu, ← D.atom_add false huv (hxv.add hyu)]
  symm
  refine D.lifted F hv hi w ht z hz hA.neg hJ.neg hB.neg (hxy.add huv) ?_
  simp only [map_mul, map_add, map_neg, Signal.shift_var, Signal.shift_rename,
    Signal.shiftVar, Sum.elim_inr, z, Bool.cond_false, Bool.cond_true]
  ring

end LocalData

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
