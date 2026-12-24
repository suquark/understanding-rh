module
public import Supplement.Copy.Split
public import Supplement.Copy.Gain

/-! An obstruction on one side of a line. Reveal the part of the assignment that is constant on the missing output coordinate. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window
open UniformDigits.Line Finset Filter Real
open scoped Classical RealInnerProductSpace
namespace LineCriterion

variable {I E A G : Type} [Fintype I] [Finite E] [Finite A] [Finite G]
    [AddCommGroup E] [AddCommGroup A] [AddCommGroup G]
    {f : I → E →+ A} {z : E →+ G} {p : I → Plane} {d : Plane}
variable {Ω : Type*} {μ : Filter Ω} {k : Type} [Field k] (J : Ice μ k)
open Split
variable {s : Finset I}

omit [Fintype I] [Finite E] [Finite A] [Finite G] in
lemma same (i : I) (hi : i ∈ s) (x : E) :
    f i (rest f z s x).val = f i x := by
  have e : f i (lift (component f z s x)) = 0 := (lift_spec _).1 i hi
  change f i (x - _) = _
  rw [map_sub,e,sub_zero]

omit [Fintype I] [Finite E] [Finite A] [Finite G] in
lemma restore (x : E) :
    z (rest f z s x).val + (component f z s x).val = z x := by
  change z (x - _) + _ = _
  rw [map_sub,(lift_spec _).2,sub_add_cancel]

omit [Finite A] in
/-- The extension is defined on the very same assignments. The price gap
is the cost of extending one independent letter to an additional site. -/
theorem witness {g : Plane} (pos : 0 < ⟪d,g⟫)
    (bad : ¬ Determines f z (visible p d g)) :
    ∃ (W : View Plane E) (ε : ℝ), table p f ≤ W ∧ 0 < ε ∧
    ∀ᶠ u in μ, J.center W u + ε ≤ J.center (W ⊔ View.copy d (z : E → G)) u := by
  let t := visible p d g
  let U := insert 0 ((univ \ t).image p)
  let X := insert d (univ.image p)
  have below : ∀ u ∈ U, ⟪u,g⟫ < ⟪d,g⟫ := by
    intro u hu
    rcases mem_insert.mp hu with hu|hu
    · simpa only [hu,inner_zero_left]
    obtain ⟨i,h,rfl⟩ := mem_image.mp hu
    exact lt_of_not_ge (fun e => (mem_sdiff.mp h).2
      (mem_filter.mpr ⟨mem_univ i,e⟩))
  let C := Base f z t
  let Z := part f z t
  let e := coordinates f z t
  have : Nonempty C := ⟨(e 0).1⟩
  have : Nontrivial ↥Z := by
    unfold Determines at bad
    push Not at bad
    obtain ⟨x,x0,nx⟩ := bad
    have hx : z x ∈ Z := AddSubgroup.mem_map.mpr ⟨x,x0,rfl⟩
    exact ⟨⟨⟨z x,hx⟩,0,fun k => nx (congrArg Subtype.val k)⟩⟩
  let Y := View.copies X (id:C → C)
  let O (b : Finset Plane) := View.copies b (id:↥Z → ↥Z)
  let V (b : Finset Plane) := Y.prod (O b)
  let W := (V U).comap e
  have refines : table p f ≤ W := by
    intro b i j w k h
    have left : (e i).1 = (e j).1 :=
      w.1 (h.symm ▸ mem_insert_of_mem (mem_image_of_mem p (mem_univ k)))
    by_cases high : k ∈ t
    · exact ((same (f:=f) (z:=z) k high i).symm.trans
        (congrArg (fun r : C => f k r.val) left)).trans (same k high j)
    have right : (e i).2 = (e j).2 :=
      w.2 (h.symm ▸ mem_insert_of_mem (mem_image_of_mem p
        (mem_sdiff.mpr ⟨mem_univ k,high⟩)))
    exact congrArg (f k) (e.injective (Prod.ext left right))
  have high : (V (insert d U)).comap e ≤ W ⊔ View.copy d (z : E → G) := by
    intro b i j h
    refine ⟨h.1.1,fun hh => ?_⟩
    rcases mem_insert.mp hh with hb|hb
    · have sameBase : (e i).1 = (e j).1 := h.1.1 (hb.symm ▸ mem_insert_self ..)
      have hi := restore (f:=f) (s:=t) (z:=z) i
      have hj := restore (f:=f) (s:=t) (z:=z) j
      change z (e i).1.val + (e i).2.val = z i at hi
      change z (e j).1.val + (e j).2.val = z j at hj
      rw [sameBase,h.2 hb] at hi
      exact Subtype.ext (add_left_cancel (hi.trans hj.symm))
    exact h.1.2 hb
  let delta := ((Cell.hull (insert d U)).width - (Cell.hull U).width) * log (Nat.card ↥Z)
  have hd : 0 < delta := mul_pos
    (sub_pos.mpr (width_strict (mem_insert_self ..) g d below))
    (log_pos (by exact_mod_cast (Finite.one_lt_card (α:=↥Z))))
  refine ⟨W,delta,refines,hd,?_⟩
  filter_upwards [J.center_mono high, J.center_comap (V U) e e.surjective,
    J.center_comap (V (insert d U)) e e.surjective, J.center_prod Y (O U),
    J.center_prod Y (O (insert d U)), J.center_copies_width ↥Z U,
    J.center_copies_width ↥Z (insert d U)] with a le r r' h h' f f'
  apply le_trans _ le
  unfold W V delta at *
  unfold O at *
  rw [r,r',h,h',f,f']
  exact le_of_eq (by ring)

end LineCriterion
end
