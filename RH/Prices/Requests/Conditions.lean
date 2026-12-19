module
public import RH.Prices.Requests.WireMoney
public import RH.Bounds.Demand.GridLaw

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Cube
open Filter Topology GridApprox Book Schedule Tensor.Tropical.Units
open OneTarget FinitePrice
open Certified.Watch
open scoped Classical Pointwise
namespace Certified.Kit.LocalSheet
variable {K : Type} [Field K] {B : Kit K} {T : Obj K Plane} {b : ℝ}

/-- "Finite after a": once the card is fixed, specify finitely many new sites.
Then require only finitely many actual rows, keyed to those sites. -/
def Forces (B : Kit K) (T : Obj K Plane) (δ : ℝ)
    (P : (Obj K Plane → ℝ) → Prop) : Prop :=
  ∀ t : Card B T, ∃ S : Finset Plane, ∀ d : Sites T, S ⊆ d.P →
    ∀ r : Replies B d.X, ∀ᶠ w in atTop,
      let v := r.price w ∘ Obj.map d.index
      v T ≤ t.value+δ → P v

namespace Forces
variable {δ : ℝ} {P Q : (Obj K Plane → ℝ) → Prop}

theorem and (p : Forces B T δ P) (q : Forces B T δ Q) :
    Forces B T δ (fun v => P v ∧ Q v) := by
  intro t
  obtain ⟨S,h⟩ := p t
  obtain ⟨U,g⟩ := q t
  refine ⟨S ∪ U, fun d sub r => ?_⟩
  filter_upwards [h d (Finset.subset_union_left.trans sub) r,
    g d (Finset.subset_union_right.trans sub) r] with w a b
  exact fun cost => ⟨a cost,b cost⟩

theorem get (p : Forces B T δ P) (seed : B.Seed) (nz : T ≠ 0) (pos : 0 < δ) :
    ∃ v, (∀ x, 0 ≤ v x) ∧ P v := by
  by_contra no
  have expensive (t : Card B T) : ∃ d : Sites T, ∀ r : Replies B d.X,
      ∀ᶠ w in atTop, t.value+δ < (r.price w ∘ Obj.map d.index) T := by
    obtain ⟨S,h⟩ := p t
    let d := Sites.add T S
    refine ⟨d, fun r => ?_⟩
    filter_upwards [h d (Sites.subset T S) r] with w ok
    exact lt_of_not_ge fun e => no ⟨_,fun _ => r.nn w _,ok e⟩
  exact bounded nz seed pos expensive

theorem mono {e : ℝ} (p : Forces B T δ P) (le : e ≤ δ)
    (imp : ∀ v, P v → Q v) : Forces B T e Q := by
  intro t
  obtain ⟨S,h⟩ := p t
  refine ⟨S,fun d sub r => ?_⟩
  filter_upwards [h d sub r] with w h'
  exact fun low => imp _ (h' (low.trans (add_le_add_right le _)))

end Forces
end Certified.Kit.LocalSheet
