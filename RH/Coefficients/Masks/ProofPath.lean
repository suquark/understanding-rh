module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Approximation.Offers
public import RH.Coefficients.Masks.ProofScalar

/-!
# Modeling a read

Suppose each of finitely many paths reads the same signal as a sum
of tapped summands; the summands are taken from a single finite
pool. We turn this data into a regular linear model. Each path is
assigned a pivot, namely the summand with lowest intercept, and
the model taps at this pivot placement the relation comparing
the path with a common reference path. For regularity we choose
the path with best pivot intercept as reference.

Choose one summand from each path. The table includes every such tuple.
Changing only the choice on path i moves every summand of that path
to the same affine placement. No minimizer on the plane is needed.
-/

open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion

variable {R K L X Y I J : Type} [CommRing R] [Field K]

/-! ## Geometry of a common tap -/

private lemma below_of_le (r : Y → Pair) (hinj : Function.Injective (fun y => (r y).b))
    {x y} (h : (r x).b ≤ (r y).b) : Below (r x) (r y) :=
  h.eq_or_lt.imp (fun e => congrArg r (hinj e)) id

/-- Sum the differences between the pivot and the chosen summand of
each path. Adding back the chosen summand of path i cancels its choice,
so every other summand on that path admits the identical placement. -/
private lemma path_taps [Finite Y] [Finite I] [Nonempty I] (r : Y → Pair)
    (hinj : Function.Injective (fun y => (r y).b))
    {s : I → Finset Y} {g : PL}
    (hg : ∀ p, ∃ i, ∀ y ∈ s i, g p ≤ r y p)
    (d : I → Y) (hmem : ∀ i, d i ∈ s i)
    (hmin : ∀ i, ∀ y ∈ s i, (r (d i)).b ≤ (r y).b)
    (i₀ : I) (hmax : ∀ i, (r (d i)).b ≤ (r (d i₀)).b) :
    ∃ (W : Type) (_ : Finite W) (_ : Nonempty W) (a : W → Pair),
      TopTap a 0 ∧ ∃ v : I × W → Pair,
      TopTap v (r (d i₀)) ∧ g + env a ≤ env v ∧
      ∀ k, ∃ i, ∀ y ∈ s i, ∃ w, v k = r y + a w := by
  classical
  let := Fintype.ofFinite I
  let W := ∀ i, ↥(s i)
  let o : W := fun i => ⟨d i,hmem i⟩
  let : Nonempty W := ⟨o⟩
  let b (w : W) (i : I) := r (d i) - r (w i)
  let a (w : W) := ∑ i, b w i
  let v (k : I × W) := r (k.2 k.1) + a k.2
  have pivot : a o = 0 := by simp [a,b,o]
  have lo (w : W) {x y : Pair} (hxy : Below x y) (u : Finset I) :
      Below (x + ∑ j ∈ u, b w j) y := by
    induction u using Finset.induction_on with
    | empty => simpa using hxy
    | insert j u hj ih =>
      rw [Finset.sum_insert hj, add_comm (b w j), ←add_assoc]
      rcases below_of_le r hinj (hmin j _ (w j).property) with e|e
      · simpa [b,e] using ih
      · exact .inr ((add_lt_of_neg_right _ (sub_neg.mpr e)).trans_le ih.le)
  have cancel (i : I) (w : W) :
      v (i,w) = r (d i) + ∑ j ∈ Finset.univ.erase i, b w j := by
    change r (w i) + ∑ j, b w j = _
    rw [←Finset.sum_erase_add _ _ (Finset.mem_univ i), add_left_comm,
      show b w i = r (d i) - r (w i) from rfl, add_sub_cancel, add_comm]
  refine ⟨W,inferInstance,inferInstance,a,⟨⟨o,pivot⟩,?_⟩,v,⟨⟨(i₀,o),?_⟩,?_⟩,?_,?_⟩
  · exact fun w => by simpa [a] using lo w (.refl 0) Finset.univ
  · simp [v,pivot,o]
  · rintro ⟨i,w⟩
    rw [cancel]
    exact lo w (below_of_le r hinj (hmax i)) _
  · intro p
    obtain ⟨i,hi⟩ := hg p
    rw [PL.add_apply,← le_sub_iff_add_le']
    apply env_le
    intro w
    rw [le_sub_iff_add_le']
    refine le_trans ?_ (le_env v (i,w) p)
    exact (add_le_add_left (hi _ (w i).property) _).trans_eq (Pair.add_apply ..).symm
  · rintro ⟨i,w⟩
    refine ⟨i,fun y hy => ?_⟩
    let u : W := Function.update w i ⟨y,hy⟩
    refine ⟨u,?_⟩
    have eq : v (i,w) = v (i,u) := by
      rw [cancel,cancel]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      simp [b,u,(Finset.mem_erase.mp hj).1]
    simpa [v,u] using eq

/-! ## Modeling by path relations -/

private noncomputable def coeff (s : Finset Y) : Y → R := by
  classical
  exact fun y => if y ∈ s then 1 else 0

private lemma coeff_out {s : Finset Y} {y : Y} (hy : y ∉ s) : coeff (R := R) s y = 0 :=
  ite_eq_right hy

section

variable [Fintype Y]

private lemma lin_coeff (s : Finset Y) (x : Y → Signal R L X) :
    Signal.lin (coeff s) x = ∑ y ∈ s, x y := by
  classical
  simp [Signal.lin, coeff, ite_smul]

private lemma lin_sub (A B : Y → R) (x : Y → Signal R L X) :
    Signal.lin (A - B) x = Signal.lin A x - Signal.lin B x := by
  simp [Signal.lin, sub_smul, Finset.sum_sub_distrib]

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
