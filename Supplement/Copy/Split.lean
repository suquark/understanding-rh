module
public import Supplement.Copy.Relations
public import Mathlib.Tactic.Abel

/-! Split off exactly the subgroup of outputs invisible to a chosen set of observations. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window
open UniformDigits.Line Finset Filter Real
open scoped Classical RealInnerProductSpace
namespace LineCriterion

variable {I E A G : Type} [Fintype I] [Finite E] [Finite A] [Finite G]
    [AddCommGroup E] [AddCommGroup A] [AddCommGroup G]
    {f : I → E →+ A} {z : E →+ G} {p : I → Plane} {d : Plane}
namespace Split
variable {s : Finset I}

def hidden (f : I → E →+ A) (s : Finset I) : AddSubgroup E where
  carrier := {e | ∀ i ∈ s, f i e = 0}
  zero_mem' := fun i _ => map_zero (f i)
  add_mem' := by
    intro x y a b i hi
    simp [a i hi,b i hi]
  neg_mem' := by
    intro x a i hi
    simp [a i hi]

abbrev part (f : I → E →+ A) (z : E →+ G) (s : Finset I) :=
  (hidden f s).map z

def record (f : I → E →+ A) (s : Finset I) (e : E) := fun i : ↥s => f i.val e

def rep (f : I → E →+ A) (s : Finset I) (e : E) :=
  Function.invFun (record f s) (record f s e)

omit [Fintype I] [Finite E] [Finite A] in
lemma offset (f : I → E →+ A) (s : Finset I) (e : E) :
    e-rep f s e ∈ hidden f s := by
  intro i hi
  have h := congrFun (Function.invFun_eq (f:=record f s)
    (Set.mem_range_self e)) (⟨i,hi⟩ : ↥s)
  change f i (rep f s e) = f i e at h
  simp only [map_sub,h,sub_self]

def component (f : I → E →+ A) (z : E →+ G) (s : Finset I) (e : E) : part f z s :=
  ⟨z (e-rep f s e), AddSubgroup.mem_map.mpr ⟨_,offset f s e,rfl⟩⟩

def lift (a : part f z s) : E :=
  Classical.choose (AddSubgroup.mem_map.mp a.property)

omit [Fintype I] [Finite E] [Finite A] [Finite G] in
lemma lift_spec (a : part f z s) : lift a ∈ hidden f s ∧ z (lift a) = a.val :=
  Classical.choose_spec (AddSubgroup.mem_map.mp a.property)

omit [Fintype I] [Finite E] [Finite A] [Finite G] in
lemma translate (e : E) (a : E) (h : a ∈ hidden f s) :
    (component f z s (e+a)).val = (component f z s e).val + z a := by
  have h' : rep f s (e+a) = rep f s e := by
    unfold rep
    congr 1
    funext i
    simp [record,h i.val i.property]
  change z (e+a-rep f s (e+a)) = z (e-rep f s e) + z a
  rw [h',←map_add]
  congr 1
  abel

abbrev Base (f : I → E →+ A) (z : E →+ G) (s : Finset I) :=
  {r : E // component f z s r = 0}

def rest (f : I → E →+ A) (z : E →+ G) (s : Finset I) (e : E) : Base f z s :=
  ⟨e-lift (component f z s e),by
    apply Subtype.ext
    rw [sub_eq_add_neg,translate _ _ ((hidden f s).neg_mem (lift_spec _).1),map_neg,
      (lift_spec _).2,add_neg_cancel]
    rfl⟩

omit [Fintype I] [Finite E] [Finite A] [Finite G] in
lemma component_plus (r : Base f z s) (a : part f z s) :
    component f z s (r.val + lift a) = a := by
  apply Subtype.ext
  rw [translate _ _ (lift_spec _).1,r.property,(lift_spec _).2]
  exact zero_add _

def coordinates (f : I → E →+ A) (z : E →+ G) (s : Finset I) :
    E ≃ Base f z s × part f z s where
  toFun e := (rest f z s e, component f z s e)
  invFun u := u.1.val + lift u.2
  left_inv e := sub_add_cancel e _
  right_inv u := by
    rcases u with ⟨r,a⟩
    refine Prod.ext (Subtype.ext ?_) (component_plus r a)
    change r.val + lift a - lift (component f z s (r.val + lift a)) = _
    rw [component_plus,add_sub_cancel_right]

end Split

end LineCriterion
end
