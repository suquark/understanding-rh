module
public import Supplement.Copy.Relations

/-! Visible observations need only distinguish the output. No formula has to be supplied. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window
open UniformDigits.Line Finset Filter Real
open scoped Classical RealInnerProductSpace
namespace LineCriterion

variable {I E A G : Type} [Fintype I] [Finite E] [Finite A] [Finite G]
    [AddCommGroup E] [AddCommGroup A] [AddCommGroup G]
    {f : I → E →+ A} {z : E →+ G} {p : I → Plane} {d : Plane}

omit [Finite E] [Finite G] [Finite A] in
lemma encoded (h : Test p d f z) (g : Plane) :
    Formula (table p f) (insert 0 (univ.image p)) d g
      (fun e => enter f z (z e)) := by
  by_cases pos : 0 < ⟪d,g⟫
  · let s : Good f z := ⟨visible p d g,h g pos⟩
    refine ⟨I,s.val,(fun i e => LineCriterion.send s i (f i e)),?_,?_⟩
    · funext e
      simpa only [Finset.sum_apply] using by_sum s e
    · intro i hi
      refine ⟨p i,mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)),?_,(mem_filter.mp hi).2⟩
      have loc : (table p f).Has (p i) (f i) := by
        intro e e' eq
        exact (eq i rfl)
      exact (loc.holds.mono (View.le_center _)).map (LineCriterion.send s i)
  · refine ⟨Unit,{()},fun _ e => enter f z (z e),by simp,fun _ _ => ?_⟩
    exact ⟨0,mem_insert_self ..,View.holds_zero _ _,by simpa using le_of_not_gt pos⟩

variable {Ω : Type*} {μ : Filter Ω} {k : Type} [Field k] (J : Ice μ k)

omit [Finite E] [Finite A] [Finite G] [AddCommGroup E] in
lemma pull_formula {E' : Type} {S : Finset Plane} {V : View Plane E} {g : Plane}
    {x : E → G} (a : E' → E) (h : Formula V S d g x) :
    Formula (V.comap a) S d g (x ∘ a) := by
  obtain ⟨ι,t,w,rfl,hw⟩ := h
  refine ⟨ι,t,fun i => w i ∘ a,?_,?_⟩
  · funext u
    simp only [Function.comp_apply, Finset.sum_apply]
  · intro i hi
    obtain ⟨b,hb,hold,ok⟩ := hw i hi
    exact ⟨b,hb,(hold.comap a).mono (View.comap_center_le V a),ok⟩

omit [Finite E] in
/-- The same formulas work when the central index is refined or only
some of the original assignments are retained. -/
theorem along_map {E' : Type} [Finite E'] [Nonempty E'] (a : E' → E)
    (h : Test p d f z) : Known J ((table p f).comap a) d (fun b => z (a b)) := by
  have free := sweep J (fun g => pull_formula a (encoded h g))
  let u := Function.invFun (enter f z)
  have back : Function.LeftInverse u (enter f z) := Function.leftInverse_invFun (enter_injective f z)
  refine free.step (B:=View.copy d (fun b => z (a b))) (Known.held J ?_) le_sup_right
  have hx := (label (fun b => enter f z (z (a b)))).mono
    ((show View.copy d (fun b => enter f z (z (a b))) ≤ (table p f).comap a ⊔ _ from le_sup_right).trans
      (View.le_center _))
  have hy := hx.map u
  simp only [back (z _)] at hy
  exact hy

theorem free_of_test (h : Test p d f z) : Known J (table p f) d (z : E → G) :=
  along_map J id h

end LineCriterion
end
