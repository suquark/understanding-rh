module
public import Supplement.Copy.Advance
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-! One common finite group turns every sufficient tuple of homomorphisms into an additive formula. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window
open UniformDigits.Line Finset Filter Real
open scoped Classical RealInnerProductSpace
namespace LineCriterion

variable {I E A G : Type} [Fintype I] [Finite E] [Finite A] [Finite G]
    [AddCommGroup E] [AddCommGroup A] [AddCommGroup G]
    {f : I → E →+ A} {z : E →+ G} {p : I → Plane} {d : Plane}

def Determines (f : I → E →+ A) (z : E →+ G) (s : Finset I) : Prop :=
  ∀ e : E, (∀ i ∈ s, f i e = 0) → z e = 0

def table (p : I → Plane) (f : I → E →+ A) : View Plane E :=
  View.join (fun i => View.copy (p i) (fun e => f i e))

def visible (p : I → Plane) (d g : Plane) :=
  univ.filter fun i => ⟪d,g⟫ ≤ ⟪p i,g⟫

def Test (p : I → Plane) (d : Plane) (f : I → E →+ A) (z : E →+ G) : Prop :=
  ∀ g : Plane, 0 < ⟪d,g⟫ → Determines f z (visible p d g)

abbrev Good (f : I → E →+ A) (z : E →+ G) :=
  {s : Finset I // Determines f z s}

abbrev Space (f : I → E →+ A) (z : E →+ G) :=
  G × (Good f z → I → A)

def rel (f : I → E →+ A) (z : E →+ G) : (Good f z → E) →+ Space f z where
  toFun t := (∑ s, z (t s), fun s i => if i ∈ s.val then -(f i (t s)) else 0)
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp [sum_add_distrib,ite_add_ite,add_comm]

abbrev Join (f : I → E →+ A) (z : E →+ G) :=
  Space f z ⧸ (rel f z).range

def enter (f : I → E →+ A) (z : E →+ G) (g : G) : Join f z :=
  QuotientAddGroup.mk' _ (g,0)

omit [Finite E] [Finite A] [Finite G] in
lemma enter_injective (f : I → E →+ A) (z : E →+ G) :
    Function.Injective (enter f z) := by
  intro x y h
  obtain ⟨u,hu⟩ := AddMonoidHom.mem_range.mp (QuotientAddGroup.eq.mp h)
  have u0 (s : Good f z) : z (u s) = 0 := by
    apply s.property
    intro i hi
    have e := congrFun (congrFun (congrArg Prod.snd hu) s) i
    simpa [rel,hi] using e
  have n := congrArg Prod.fst hu
  have h0 : -x+y = 0 := by simpa [rel,u0] using n.symm
  exact neg_add_eq_zero.mp h0

def send (s : Good f z) (i : I) (x : A) : Join f z :=
  QuotientAddGroup.mk' _ (0,Pi.single s (Pi.single i x))

omit [Finite E] [Finite A] [Finite G] in
lemma by_sum (s : Good f z) (e : E) :
    ∑ i ∈ s.val, send s i (f i e) = enter f z (z e) := by
  unfold send enter
  rw [← map_sum]
  apply QuotientAddGroup.eq.mpr
  refine AddMonoidHom.mem_range.mpr ⟨Pi.single s e,?_⟩
  apply Prod.ext
  · simp [rel, Pi.single_apply,apply_ite z, Prod.fst_sum]
  · funext t i
    by_cases h : t = s
    · subst t
      by_cases hi : i ∈ s.val <;>
        simp [rel,Pi.single_apply,hi,Prod.snd_sum,Finset.sum_apply]
    · simp [rel,Pi.single_apply,h,Prod.snd_sum,Finset.sum_apply]

end LineCriterion
end
