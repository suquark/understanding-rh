-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Coefficients.Wires.FireGrid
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

variable [Finite L] [Finite X] (P : PriceDescent.Window.Family G v₀ (id : Plane → Plane)) (j₀ : R →+* K)  (t : ℝ)
lemma fire_face (T : Bose R L X) (w : X → ℝ) (c : T.I → ℝ)
    (z : T.I → Signal R L X)
    (hz : ∀ l i, IsFace w (c i) (Signal.atLabel j₀ l (T.tap i)) (Signal.atLabel j₀ l (z i)))
    :
    ({T with tap := z} : Bose R L X).fire P j₀ t ≤ T.fire P j₀ t := by
  rw [← grid_fire,← grid_fire,PriceDescent.Window.Family.graded,PriceDescent.Window.Family.graded,Panel.le_rows]
  apply Costs.of_le
  rintro ⟨⟨n,d⟩,hn,hd⟩
  let U := (T.grid j₀ t)
  let V := ({T with tap := z} : Bose R L X).grid j₀ t
  let F := (Finsupp.weight w).comp (AddMonoidHom.fst _ (T.I →₀ ℕ)) -
    (Finsupp.weight c).comp (AddMonoidHom.snd (X →₀ ℕ) _)
  have h (x : (Fin n → L) × Word n d) :
      OnFace (F d) (U.sector n d x) (V.sector n d x) := by
    have h := OnFace.hot_product (f := fun i => F (x.2 i))
      (fun i => plain_face j₀ T w c z hz (x.1 i) (x.2 i))
    rw [← map_sum,x.2.sum_eq] at h
    exact h
  have h0 : F d = 0 := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hd
    exact (h x).weight_zero hx
  have eq : V.sector n d = U.sector n d :=
    funext fun x => (h x).eqn.trans (ite_eq_left h0)
  refine ⟨⟨⟨n,d⟩,hn,eq ▸ (show V.sector n d ≠ 0 from hd)⟩,Eventually.of_forall fun u => ?_⟩
  change P.grade V _ u ≤ P.grade U _ u + 0
  simp only [PriceDescent.Window.Family.grade,eq,add_zero]
  exact le_rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
