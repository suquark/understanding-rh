module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Requests.StablePaper

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open Certified Certified.Watch OneTarget Filter Topology Certified.Kit.LocalSheet
open scoped Classical
namespace Certified.Watch
open Kit
variable {K : Type} [Field K] (Z : Kit K)

/-- The same finite set of price ceilings works for every target in the
request. Enlarging the request may change all price readings. -/
abbrev paper := LocalSheet.Coupling.paper Z

theorem paper_live (seed : Z.Seed) : (paper Z).NeBot :=
  LocalSheet.Coupling.paper_live Z seed

theorem paper_raw (S : Finset Plane) (P : (Obj K Plane → ℝ) → Prop)
    (h : ∀ {T : Obj K Plane} (d : Sites T), S ⊆ d.P →
      ∀ r : Replies Z d.X, ∀ᶠ w in atTop, P (r.price w ∘ Obj.map d.index)) :
    ∀ᶠ p in paper Z, P p := by
  exact LocalSheet.Coupling.paper_raw Z S P h

theorem paper_nn : ∀ᶠ p in paper Z, ∀ x, 0 ≤ p x :=
  paper_raw Z ∅ _ fun _ _ r => Eventually.of_forall fun w _ => r.nn w _

theorem paper_one : ∀ᶠ p in paper Z, p 1 = 0 :=
  paper_raw Z ∅ _ fun _ _ r => by simpa only [Function.comp_apply,map_one] using r.unit

theorem paper_zero : ∀ᶠ p in paper Z, p 0 = 0 :=
  paper_raw Z ∅ _ fun _ _ r => Eventually.of_forall fun w => by
    simp only [Function.comp_apply,map_zero,r.zero]

theorem paper_mul {x y : Obj K Plane} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∀ᶠ p in paper Z, p (x*y) = p x+p y := by
  apply paper_raw Z ∅
  intro T d _ r
  simp only [Function.comp_apply,map_mul]
  exact r.mul ((Obj.map_eq_zero _ _).not.mpr hx) ((Obj.map_eq_zero _ _).not.mpr hy)

theorem paper_res {x y : Obj K Plane} (h : x.Res y) :
    ∀ᶠ p in paper Z, p y ≤ p x :=
  paper_raw Z ∅ _ fun d _ r => r.res (h.map d.index)

theorem paper_pure (r : Raw K Plane) (h : r.lay.Pure r.val) :
    ∀ᶠ p in paper Z, p r.obj = 0 := by
  filter_upwards [paper_nn Z,paper_one Z,paper_res Z (Obj.Res.pure (r:=r) one_ne_zero h)]
    with p nn e a
  exact le_antisymm (a.trans_eq e) (nn _)

namespace Width
theorem powered {x : Obj K Plane} (h : x ≠ 0) (d : ℕ) :
    ∀ᶠ p in paper Z, p (x^d) = (d:ℝ) * p x := by
  induction d with
  | zero => simpa using paper_one Z
  | succ d ih =>
    filter_upwards [ih, paper_mul Z (pow_ne_zero d h) h] with p a b
    rw [pow_succ,b,a,Nat.cast_succ,add_mul,one_mul]
end Width

theorem paper_two (a b : Plane) :
    ∀ᶠ p in paper Z, p (Raw.edge K a b (Fin 2)).obj = dist a b := by
  apply paper_raw Z {a,b}
  intro T d sub r
  exact Eventually.of_forall fun w => by
    simp only [Function.comp_apply,← Raw.map_obj,Raw.map_edge,r.two,
      d.site (sub (by simp : a ∈ ({a,b} : Finset Plane))),
      d.site (sub (by simp : b ∈ ({a,b} : Finset Plane)))]

/-- For a larger alphabet the requested absolute error is measured in nats. -/
theorem paper_edge (a b : Plane) (U : Type) [Finite U] [Nonempty U]
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ p in paper Z,
      |p (Raw.edge K a b U).obj * Real.log 2 - dist a b * Real.log (Nat.card U)| ≤ ε := by
  apply paper_raw Z {a,b}
  intro T d sub r
  have pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp only [Function.comp_apply,← Raw.map_obj,Raw.map_edge]
  filter_upwards [r.wire_close (d.index a) (d.index b) U (div_pos he pos)] with w h
  rw [d.site (sub (by simp : a ∈ ({a,b} : Finset Plane))),
    d.site (sub (by simp : b ∈ ({a,b} : Finset Plane)))] at h
  have pay := (le_div_iff₀ pos).mp h
  rw [←abs_of_pos pos,←abs_mul,sub_mul,mul_assoc,bits,Real.logb,div_mul_cancel₀ _ pos.ne'] at pay
  exact pay

end Certified.Watch
