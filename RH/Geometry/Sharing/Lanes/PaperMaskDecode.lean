module
public import RH.Geometry.Sharing.Lanes.PaperVisible
import RH.Coefficients.Bose.Coeff
import RH.Bounds.PrimePowers.Readout.Change

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
open Certified.RationalRead.LocalBound.FiniteDemand
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
open NumberField
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
variable {K : Subfield ℂ} [NumberField K] {L α : Type} [Finite L] [Fintype α]
  (Z : Kit K) (j : 𝓞 ℚ →+* K) (t : ℝ) (V : View Plane L) (M : α → Mask) (x : α → L → 𝓞 ℚ)

private theorem decode_system {Y C J : Type} [Finite Y] [Fintype C]
    (T : Bose (𝓞 ℚ) L Y)
    (W : View Plane (L × C)) (s : Plane) (g : L → J)
    (hW : V.comap Prod.fst ≤ W)
    (hV : T.label ≤ V ⊔ View.copy s g)
    (A : L × C → K) (D : L × C → J → K)
    (hD : W.Has s D)
    (hdecode : ∀ l i, ∑ c, A (l, c) * D (l, c) i = if g l = i then 1 else 0) :
    Costs (plus Z) ((T.map j).graded t 1).reading
      ((((T.comap Prod.fst).setLabel W).map j).graded t 1).reading 0 := by
  refine Graded.finite_visible Z _ _ rfl rfl rfl ?_ V s g hW hV A D
    (fun _ _ h => funext fun k => congrFun (hD h) k) (fun l k => hdecode l k)
  intro l c
  have e := (T.map j).powers_comap (Prod.fst : L × C → L)
  ext d
  dsimp [Bose.graded]
  congr 4
  exact congrFun (e d.2) (l,c)

theorem decode {C J : Type} [Fintype C]
    (W : View Plane (L × C)) (s : Plane) (g : L → J)
    (hW : V.comap Prod.fst ≤ W)
    (A : L × C → K) (D : L × C → J → K)
    (hD : W.Has s D)
    (hdecode : ∀ l i, ∑ c, A (l, c) * D (l, c) i = if g l = i then 1 else 0) :
    Costs (plus Z) (rate j (V ⊔ View.copy s g) M x t)
      (rate j W M (fun i => x i ∘ Prod.fst) t) 0 := by
  have full := decode_system Z j t V ((V ⊔ View.copy s g).maskBose M x)
    W s g hW le_rfl A D hD hdecode
  rw [View.comap_maskBose] at full
  change Costs (plus Z) (data j (V ⊔ View.copy s g) M x t).reading
    (data j W M (fun i => x i ∘ Prod.fst) t).reading 0 at full
  intro r ε he
  obtain ⟨a,ha⟩ := full r ε he
  refine ⟨a,?_⟩
  filter_upwards [ha] with u ⟨b,hb,le⟩
  refine ⟨b,hb,?_⟩
  unfold rate
  unfold Graded.reading at le
  rw [sub_add_eq_add_sub,sub_add_eq_add_sub]
  exact sub_le_sub le le_rfl
end OAI.NumberTheory.ExtendedRiemannHypothesis.Thermal.Witness
end
