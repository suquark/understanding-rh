module
public import RH.Prices.Interpolate.Alignment
public import RH.Prices.Layer.StockContract

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open scoped Classical Pointwise
noncomputable section
namespace FiniteStock
open Finset
variable {K S T : Type} [Field K]

variable {ι : Type} [Fintype ι] {r b : Cube.Batch}

theorem rowProd (R : Rows K S) {I : Type*} (s : Finset I)
    (a : I → Obj K S) (nz : ∀ x ∈ s, a x ≠ 0) :
    ∀ᶠ p in R.rows, p (∏ x ∈ s, a x) = ∑ x ∈ s, p (a x) := by
  induction s using Finset.induction_on with
  | empty => simpa using R.laws.one
  | insert x s hx ih =>
    have k (y) (m : y ∈ s) := nz y (Finset.mem_insert_of_mem m)
    filter_upwards [ih k,R.laws.mul (nz x (Finset.mem_insert_self ..))
      (Finset.prod_ne_zero_iff.mpr k)] with p h e
    rw [Finset.prod_insert hx,Finset.sum_insert hx,← h]
    exact e


def cutRows (R : Rows K S) (i : T → S) : Rows K T :=
  ⟨_,inferInstanceAs (R.rows.map (fun p x => p (Obj.map i x))).NeBot,
    pull_rows R.laws i,pull_cap R.cap i⟩

lemma cutAll {R : Rows K S} {i : T → S} {P : Price K T → Prop} :
    (∀ᶠ q in (cutRows R i).rows, P q) ↔ (∀ᶠ p in R.rows, P (p ∘ Obj.map i)) :=
  eventually_map

lemma label_map (p : Price K S) (f : T → S) (g : ι → T) :
    label (p ∘ Obj.map f) g = label p (f ∘ g) := by
  simp only [label,Function.comp_apply,←Raw.map_obj,Raw.map_label]

lemma sublabel {U : Type} [Finite T] [Finite U] (R : Rows K S) {f : T → S} {g : U → S}
    (h : Set.range f ⊆ Set.range g) : ∀ᶠ p in R.rows, label p f ≤ label p g :=
  R.laws.res (Raw.label_drop _ h)

def baseline (p : Price K (Boundary ι r)) : ℝ :=
  r.side * ∑ c, label p (pins c)

lemma pin_cost (A : Rows K (Boundary ι r)) :
    ∀ᶠ p in A.rows, p (pinTable K ι r) = baseline p := by
  let v := fun c => (Raw.label K (pins (r:=r) (ι:=ι) c) (Fin 2)).obj
  filter_upwards [rowProd A univ v (fun _ _ => Raw.label_ne _ _ _),
    A.laws.pow (∏ c, v c) r.side] with p h e
  exact e.trans (congrArg ((r.side:ℝ) * ·) h)

lemma expense (A : Rows K (Sites ι r b)) :
    ∀ᶠ q in A.rows, q (scaffold K ι r b).obj =
      J ι r b * (r.side * ∑ c, label q (span b c)) := by
  let v : Cell ι r × Fin (r.side * J ι r b) → Obj K (Sites ι r b) :=
    fun c => (Raw.label K (span b c.1) (Fin 2)).obj
  filter_upwards [rowProd A univ v (fun _ _ => Raw.label_ne _ _ _)] with q h
  unfold scaffold
  rw [Raw.pi_obj]
  refine h.trans ?_
  rw [Fintype.sum_prod_type]
  change (∑ c, ∑ _ : Fin (r.side * J ι r b), label q (span b c)) = _
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,← mul_sum]
  ring

lemma expense_le (A : Rows K (Sites ι r b)) :
    ∀ᶠ q in A.rows, (∀ c, label q (span b c) ≤ label (q ∘ Obj.map Sum.inl) (pins c)) →
    q (scaffold K ι r b).obj ≤ J ι r b * baseline (q ∘ Obj.map Sum.inl) := by
  filter_upwards [expense A] with q e h
  rw [e,baseline]
  gcongr with c
  exact h c

lemma pins_le (A : Rows K (Sites ι r b)) (c) :
    ∀ᶠ q in A.rows, label (q ∘ Obj.map Sum.inl) (pins c) ≤ label q (span b c) := by
  simp only [label_map]
  apply sublabel A
  rintro _ ⟨z,rfl⟩
  exact ⟨.inl z,rfl⟩

lemma expense_ge (A : Rows K (Sites ι r b)) :
    ∀ᶠ q in A.rows, J ι r b * baseline (q ∘ Obj.map Sum.inl) ≤ q (scaffold K ι r b).obj := by
  filter_upwards [expense A,eventually_all.mpr (pins_le A)] with q e h
  rw [e,baseline]
  gcongr with c
  exact h c

lemma floor (A : Rows K (Sites ι r b)) :
    ∀ᶠ p in A.rows, (J ι r b:ℝ) * p (Obj.map Sum.inl (pinTable K ι r)) ≤
      p (scaffold K ι r b).obj := by
  filter_upwards [expense_ge A,cutAll.mp (pin_cost (cutRows A Sum.inl))] with p h e
  exact (congrArg ((J ι r b:ℝ) * ·) e).trans_le h

lemma width_gap (A : Rows K (Sites ι r b)) :
    ∀ᶠ q in A.rows, ∀ {g : ℝ}, q (scaffold K ι r b).obj ≤
      J ι r b * (baseline (q ∘ Obj.map Sum.inl) + g) →
      ∀ c, label q (span b c) - label (q ∘ Obj.map Sum.inl) (pins c) ≤ r.h ^ 2 * g := by
  filter_upwards [expense A,eventually_all.mpr (pins_le A)] with q e h g paid c
  rw [e,mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (J_pos ..)),← sub_le_iff_le_add',
    baseline,← mul_sub,← sum_sub_distrib] at paid
  rw [← r.inv_side, le_inv_mul_iff₀ (Nat.cast_pos.mpr r.side_pos)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) paid
  exact single_le_sum (fun i _ => sub_nonneg.mpr (h i)) (mem_univ c)

end FiniteStock
