module
public import RH.Prices.Market.RowWindow

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open scoped Classical Pointwise
noncomputable section
namespace FiniteStock
variable {K S T I : Type} [Field K] {A : Rows K S} {B : Rows K T} {C : Rows K I}

open Cube

lemma retract (A : Rows K S) {i : S → T} {k : T → S} (e : Function.LeftInverse k i) :
    Leads A i (viewed A k) := by
  rintro a b m ⟨δ,d,h⟩
  refine ⟨δ,d,eventually_map.mpr ?_⟩
  filter_upwards [h] with p z
  simpa only [Function.comp_apply,Obj.map_map,e.id,Obj.map_id] using
    (show (m:ℝ)*p (Obj.map (k ∘ i) a) + δ ≤ p (Obj.map (k ∘ i) b) by
      simpa only [e.id,Obj.map_id] using z)

lemma collapse_budget {x : Obj K S} {n : ℕ} (h : BinaryProduct x n)
    {D : Type} [Finite D] (Q : Rows K T) (f : D → T) (k : S → T)
    (sub : Set.range k ⊆ Set.range f) :
    ∀ᶠ p in Q.rows, p (Obj.map k x) ≤ n * label p f := by
  obtain ⟨L,tL,hl,F,rfl,b⟩ := h
  have live (l) : Obj.map k (F l) ≠ 0 := by
    obtain ⟨D,_,g,e⟩ := b l
    simp [e]
  have bound (l) : ∀ᶠ p in Q.rows, p (Obj.map k (F l)) ≤ label p f := by
    obtain ⟨D,_,g,e⟩ := b l
    rw [e,← Raw.map_obj,Raw.map_label]
    exact Q.laws.res (Raw.label_drop _ (show Set.range (k ∘ g) ⊆ Set.range f from
      fun _ ⟨i,ei⟩ => sub ⟨g i,ei⟩))
  rw [map_prod]
  filter_upwards [Q.product Finset.univ _ live,eventually_all.mpr bound,
    Q.laws.nonneg (Raw.label K f (Fin 2)).obj] with p sum cost nn
  rw [sum]
  refine (Finset.sum_le_sum (g:=fun _ => label p f) fun l _ => cost l).trans ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) nn

variable {w : Cube.Checked.Outline K} {d : Device K S w.B}
def shrink (f : w.B → T) : T ⊕ d.X → T :=
  Sum.elim id (fun _ => f (Classical.arbitrary w.B))

lemma collapse (h : BinaryProduct d.scaffold.obj (w.C * d.J))
    (f : w.B → T) (Q : Rows K T) :
    let k := shrink (w:=w) (d:=d) f
    (∀ᶠ a in (viewed Q k).rows, a (Obj.map (Sum.map f id) d.scaffold.obj)
      ≤ (w.C:ℝ)*d.J*label (a ∘ Obj.map (Sum.inl ∘ f)) id) ∧
    ∀ i W, ∀ᶠ a in (viewed Q k).rows,
      a (Obj.map (Sum.map f id) (d.place i W)) = 0 := by
  intro k
  let x := Classical.arbitrary w.B
  constructor
  · apply eventually_map.mpr
    have sub : Set.range (k ∘ Sum.map f id) ⊆ Set.range f := by
      rintro _ ⟨b|y,rfl⟩
      · exact ⟨b,rfl⟩
      · exact ⟨x,rfl⟩
    filter_upwards [collapse_budget h Q f _ sub] with p v
    have eq : k ∘ (Sum.inl ∘ f) = f := rfl
    rw [Nat.cast_mul] at v
    simp only [Function.comp_apply,Obj.map_map,label]
    rw [eq,← Raw.map_obj f (Raw.label _ _ _),Raw.map_label,Function.comp_id]
    exact v
  · intro i W
    apply eventually_map.mpr
    filter_upwards [colocate Q W (f x)] with p v
    simp only [Device.place,Function.comp_apply,Obj.map_map]
    exact v
end FiniteStock
