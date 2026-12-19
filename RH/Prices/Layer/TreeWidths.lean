module
public import RH.Prices.Layer.TreeKeep

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open scoped Classical Pointwise
noncomputable section
namespace FiniteStock
variable {K S T I : Type} [Field K] {A : Rows K S} {B : Rows K T} {C : Rows K I}

open Cube
open Finset
open scoped BigOperators
variable {ι X : Type} [Fintype ι] [Fintype X] {r b : Cube.Batch}

theorem smooth_expense (R : Rows K X) (k : I → X)
    (a : Boundary ι r → I) (b : Cube.Batch) :
    ∀ᶠ p in R.rows, ∀ h : IsPseudo (distTable p), letI := h.space
      ∀ g : Mesh ι X, Averaged (MidCost p k (scaffold K ι r b).obj) b.n ((k ∘ a) ∘ mark r b) g →
        p (Obj.map (fill b (k ∘ a) g) (scaffold K ι r b).obj) ≤
          (J ι r b:ℝ)*p (Obj.map (k ∘ a) (pinTable K ι r)) := by
  filter_upwards [shifted r b R (k ∘ a)] with p steps h
  let := h.space
  intro g smooth
  refine smooth (fun g => p (Obj.map (fill b (k ∘ a) g) _) ≤ _) steps ?_
  intro u v w hu hv _ cv
  let j : Sites ι r b → I ⊕ (ι → ℕ) := Sum.elim (Sum.inl ∘ a) (fun x => .inr x.val)
  have f (g : Mesh ι X) : Sum.elim k g ∘ j = fill b (k ∘ a) g := by
    funext x
    cases x <;> rfl
  have law := cv j
  rw [f,f,f] at law
  exact law.trans (by linarith only [hu,hv])

theorem tile_width {c : Cube.Checked.HeldCase K ι} {S : Type} [Finite S]
    (R : Rows K X) (r b : Cube.Batch)
    (budget : (Fintype.card ι:ℝ) * tol c.v c.allowance r.h ≤ 1/16)
    (k : S → ι) :
    ∀ᶠ p in R.rows, ∀ h : IsPseudo (distTable p), letI := h.space
      ∀ D : Slab c.v r b (tol c.v c.allowance r.h) X,
        ∀ x ∈ grid ι D.m, (N r b:ℝ) * label p (stencil D.g x ∘ k) ≤
        (∑ i ∈ (Set.finite_range k).toFinset, dist (c.v i) 0) + 1/8 := by
  let H := (Set.finite_range k).toFinset
  let l := (Subtype.val : ↥H → ι)
  have cost : ∀ᶠ p in R.rows, ∀ v : ι → X, ∀ y : X, label p (v ∘ k) ≤
      ∑ j : H, distTable p y (v (l j)) := by
    refine eventually_all.mpr fun v => eventually_all.mpr fun y => ?_
    have sub : Set.range (v ∘ k) ⊆ Set.range (v ∘ l) := by
      rintro _ ⟨i,rfl⟩
      exact ⟨⟨k i,by simp [H]⟩,rfl⟩
    filter_upwards [sublabel R sub,star R (v ∘ l) y] with p a e using a.trans e
  filter_upwards [cost] with p fee h
  let := h.space
  intro D x hx
  have e : label p (stencil D.g x ∘ k) ≤ ∑ j : H, dist (D.g x) (stencil D.g x (l j)) :=
    fee (stencil D.g x) (D.g x)
  refine (mul_le_mul_of_nonneg_left e (show (0:ℝ) ≤ N r b by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_attach H (fun i => N r b * dist (D.g x) (stencil D.g x i))).le.trans ?_
  refine (Finset.sum_le_sum (fun i _ => D.axis x hx i)).trans ?_
  simp only [Finset.sum_add_distrib,dist_zero_right,Finset.sum_const,nsmul_eq_mul]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr H.card_le_univ)
    D.tol_pos.le).trans (budget.trans (by norm_num)))

end FiniteStock
