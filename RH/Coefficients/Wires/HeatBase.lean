module
public import RH.Coefficients.Wires.HeatWire
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
open Graded Panel
variable {Ω : Type*} {G : Filter Ω} {K : Type} [Field K] {v₀ : AbsoluteValue K ℝ} {R L X Y : Type} [CommRing R]

attribute [local implicit_reducible] empty model
variable (P : PriceDescent.Window.Family G v₀ (id : Plane → Plane)) (j₀ : R →+* K) (hnv : IsNonarchimedean v₀) {t : ℝ}

include hnv in
theorem fire_model_wire_rows (D : Ω → Plane → ℝ) (hw : P.WireLengths D)
    (ht : 0 < t) (r a : Pair) (h : a.b < r.b) :
    (model (fun _ : Unit => r) (fun _ : Unit => a) (fun _ _ => (1 : R))).fire P j₀ t =
      showRows G (fun _ : Unit => fun u =>
        Word.wireValue (D u (a.site - r.site)) ((a.b - r.b) / t)) := by
  let T : Bose R Unit Unit := model (fun _ => r) (fun _ : Unit => a) (fun _ _ => 1)
  rw [← grid_fire]
  refine Graded.heat_value_rows P hnv D hw (I := Unit) (T.grid j₀ t) () () ?_
    (div_neg_of_neg_of_pos (sub_neg.mpr h) ht) ?_
  · intro l d
    have htap : T.tap () = Signal.var () := by simp [T, model, Signal.lin]
    change MvPolynomial.lcoeff K d.1 (Signal.atLabel j₀ l (T.powers d.2)) = _
    rw [Finsupp.unique_single d.2, powers_single, htap, map_pow, Signal.atLabel_var,
      MvPolynomial.lcoeff_apply,MvPolynomial.coeff_X_pow]
    simp [Finsupp.ext_iff, Unique.forall_iff,eq_comm]
  · intro d hd
    simp [grid, score, T, model, Finsupp.sum_fintype, hd]
    ring

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
