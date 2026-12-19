module
public import RH.Prices.Layer.TreeLower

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

variable {c : Trial K ι} {A : ℝ} [Nonempty ι]

theorem Plan.guarantee (ok : Plan c A r) (cert : Holds c) (R : Rows K (Sites ι r b))
    (cl : Settled R.rows id)
    (pass : ∀ᶠ p in R.rows, Pass (c.outline r) (p ∘ Obj.map Sum.inl)) :
    ∀ᶠ q in R.rows, (Cube.J ι r b:ℝ) * (q (Obj.map Sum.inl (pinTable K ι r)) + c.γ - 1) ≤
      q (scaffold K ι r b).obj + ∑ x : Tile ι r b, q ((device K ι r b).place x c.T) := by
  obtain ⟨u,hu⟩ := sum_line univ (fun x : Tile ι r b => (device K ι r b).place x c.T)
  let l : Line (Obj K (Sites ι r b)) := .mul (Cube.J ι r b)
    (.sub (plus (.var (Obj.map Sum.inl (pinTable K ι r))) (.fixed c.γ)) (.fixed 1))
  let v := plus (.var (scaffold K ι r b).obj) u
  suffices ∀ᶠ p in R.rows, l.val p ≤ v.val p by simpa [l,v,plus,hu] using this
  apply prove_le cl l v
  intro B sub ε he gap
  obtain ⟨X,_,Q,k,old,hit⟩ := ok.gain cert B (pass.filter_mono sub)
  have saved := old.le (plus v (.fixed ε)) l (by simpa [plus] using gap)
  obtain ⟨p,top,bottom⟩ := (saved.and hit).exists
  have low : l.val (p ∘ Obj.map k) ≤ v.val (p ∘ Obj.map k) := by
    simpa [l,v,plus,hu] using bottom
  have high : v.val (p ∘ Obj.map k) + ε ≤ l.val (p ∘ Obj.map k) := by
    simpa [plus] using top
  exact (lt_add_of_pos_right _ he).not_ge (high.trans low)

variable {X : Type} [PseudoMetricSpace X] {p : Price K X}
  (D : Slab c.v r b (tol c.v c.allowance r.h) X) {a : Boundary ι r → X}

omit [Nonempty ι] in
lemma Plan.upper_by_motion (ok : Plan c A r) (cost : Costs c A p) (remote : Remote p c r b D.F D.y) (e : distTable p = dist)
    (near : Pass (c.outline r) (p ∘ Obj.map a)) (hF : D.F = a ∘ far r) :
    let err (x : ι → ℕ) := 1/16 + (∑ i, D.loss x i) * A
    (𝔼 x ∈ grid ι D.m, err x) ≤ 5/16 ∧
      ∀ x, ∀ W ∈ c.Q, (N r b:ℝ)*p (Obj.map (stencil D.g x) W.1) ≤ W.2 + err x := by
  intro err
  have loss := (mul_le_mul_of_nonneg_right
    (Frame.loss_part c.v c.sites _ D.tol_pos.le) ok.nn).trans ok.loss
  constructor
  · unfold err
    rw [expect_add_distrib, expect_const (grid_nonempty D.m_pos), ← expect_mul, expect_sum_comm]
    have h := mul_le_mul_of_nonneg_right (sum_le_sum (s := univ) fun i _ => D.loss_avg i) ok.nn
    linarith only [h,loss]
  · intro x W hW
    have h := cost.movement W.1 (mem_insert_of_mem (mem_image_of_mem Prod.fst hW))
      (stencil D.g x) (D.y x)
    rw [e] at h
    have v := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (N r b))
    rw [mul_add,← mul_assoc,Finset.mul_sum] at v
    unfold err
    rw [← add_assoc]
    exact v.trans (add_le_add (chord_cost D remote near hF x (Finset.mem_insert_of_mem hW)) le_rfl)
end FiniteStock
