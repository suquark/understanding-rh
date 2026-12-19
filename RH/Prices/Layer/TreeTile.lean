module
public import RH.Prices.Layer.TreeKeep
public import RH.Prices.Layer.StockHyp

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open scoped Classical
noncomputable section
namespace FiniteStock
variable {K I J T : Type} [Field K] {A : Rows K I} {B : Rows K J} {C : Rows K T}

open Cube
open Finset
open scoped BigOperators
variable {ι : Type} [Fintype ι] {r b : Cube.Batch}
local notation "Trial" => Cube.Checked.HeldCase

variable {X : Type} {R : Rows K X} {p : Price K X} {c : Trial K ι} {A : ℝ}

structure Costs (c : Trial K ι) (A : ℝ) (p : Price K X) : Prop where
  movement : ∀ W ∈ c.L, ∀ f g : ι → X, p (Obj.map f W) ≤ p (Obj.map g W) +
    (∑ i, distTable p (f i) (g i)) * A
  nonneg : ∀ g : ι → X, 0 ≤ p (Obj.map g c.T)

theorem Plan.costs [Fintype X] (ok : Plan c A r) (R : Rows K X) :
    ∀ᶠ p in R.rows, Costs c A p := by
  have mv := (eventually_all_finset c.L).mpr fun W hW => eventually_all.mpr fun f =>
    eventually_all.mpr fun g => ok.motion R f g hW
  have nn := eventually_all.mpr fun g => R.laws.nonneg (Obj.map g c.T)
  exact mv.and nn |>.mono fun _ h => ⟨h.1,h.2⟩

def AtScale (c : Trial K ι) (n : ℝ) (p : Price K X) : Prop :=
  ∀ g : ι → X, (∀ i, ∀ j ∈ c.sites, |n*distTable p (g i) (g j) - dist (c.v i) (c.v j)| ≤ c.η) →
    n*p (Obj.map g c.Y) ≤ c.y + 1/16 → c.γ - 1/8 ≤ n*p (Obj.map g c.T)

lemma at_scale [Fintype X] (R : Rows K X) (cert : Holds c) {n : ℝ} (hn : 0 ≤ n) :
    ∀ᶠ p in R.rows, AtScale c n p := by
  refine eventually_all.mpr fun g => ?_
  have v := cert (R.read g n hn)
  unfold Rows.read at v
  rw [eventually_map] at v
  filter_upwards [v] with p h k
  apply h
  intro i j hj
  simpa only [distTable, mapped] using k i j hj

variable [PseudoMetricSpace X]
    (D : Slab c.v r b (tol c.v c.allowance r.h) X) {a : Boundary ι r → X}

lemma chord_cost (remote : Remote p c r b D.F D.y)
    (near : Pass (c.outline r) (p ∘ Obj.map a)) (hF : D.F = a ∘ far r)
    (x : ι → ℕ) {W} (hw : W ∈ c.tests) :
    (N r b:ℝ) * p (Obj.map (D.y x) W.1) ≤ W.2 + 1/16 := by
  have u := remote W hw x
  have h := (accept_near near).2 W hw
  rw [Function.comp_apply,Obj.map_map,← hF] at h
  exact u.trans h

lemma Plan.local_floor (ok : Plan c A r) (cert : AtScale c (N r b) p)
    (cost : Costs c A p) (remote : Remote p c r b D.F D.y) (e : distTable p = dist)
    (near : Pass (c.outline r) (p ∘ Obj.map a)) (hF : D.F = a ∘ far r)
    (x : ι → ℕ) :
    c.γ - 1/8 ≤ (N r b:ℝ) * p (Obj.map (stencil D.g x) c.T) + D.bill c.sites x * A := by
  by_contra! fail
  let f := stencil D.g x
  let g := D.y x
  have bound : D.bill c.sites x ≤ c.η := by
    by_contra! large
    have hhigh := ok.pay.trans (mul_le_mul_of_nonneg_right large.le ok.nn)
    have n := mul_nonneg (Nat.cast_nonneg (α:=ℝ) (N r b)) (cost.nonneg (stencil D.g x))
    linarith only [fail,hhigh,n]
  have test : c.γ - 1/8 ≤ (N r b:ℝ)*p (Obj.map g c.T) := by
    refine cert g (fun i j hj => ?_) ?_
    · rw [e]
      exact (D.pair_le_bill c.sites x i j hj).trans bound
    · exact chord_cost D remote near hF x (show (c.Y,c.y) ∈ c.tests from Finset.mem_insert_self ..)
  have u := cost.movement c.T c.target g f
  rw [e] at u
  simp_rw [show ∀ i, dist (g i) (f i) = dist (f i) (g i) from fun _ => dist_comm ..] at u
  have v := mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) (N r b))
  rw [mul_add,← mul_assoc,Finset.mul_sum] at v
  exact fail.not_ge (test.trans (v.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (D.loss_le_bill c.sites x) ok.nn))))

lemma Plan.average (ok : Plan c A r) (cert : AtScale c (N r b) p)
    (cost : Costs c A p) (remote : Remote p c r b D.F D.y) (e : distTable p = dist)
    (near : Pass (c.outline r) (p ∘ Obj.map a)) (hF : D.F = a ∘ far r) :
    c.γ - 3/8 ≤ (N r b:ℝ) * 𝔼 x ∈ grid ι D.m, p (Obj.map (stencil D.g x) c.T) := by
  have avg := le_expect (grid_nonempty (ι := ι) D.m_pos)
    (fun x _ => ok.local_floor D cert cost remote e near hF x)
  have small := (mul_le_mul_of_nonneg_right (D.bill_avg c.sites) ok.nn).trans ok.loss
  rw [expect_add_distrib, ← mul_expect, ← expect_mul] at avg
  linarith only [avg,small]
end FiniteStock
