module
public import RH.Bounds.Lower.DemandWeightedRead
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real Certified Certified.Watch
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
variable {k E F : Type} [Field k] [Finite E] [Finite F]
    {Ω : Type*} {G : Filter Ω} (J : Ice G k)

variable {ι A : Type} [Finite ι] [Nonempty ι] [Finite A] [AddCommGroup A]
  {V W : View Plane E} {x : E → A} {s : ι → Finset Plane} {Y : E → k}

omit [AddCommGroup A] in
lemma copy_join_ires (R : Subring k) (Y : E → k) (a : Finset Plane) (hx : V.Has 0 x) :
    (V.prod (View.copies a (id : A → A)).center).IRes R (tmul Y 1) (V ⊔ View.copies a x) Y := by
  let m (z : E × A) : R := if z.2 = x z.1 then 1 else 0
  have h : (V.prod (View.copies a (id : A → A)).center).Pure m := by
    apply View.Has.pure (s:=0)
    intro p q h
    unfold m
    rw [show p.2 = q.2 from h.2.2 rfl,hx h.1]
  let := Fintype.ofFinite E
  refine (View.ires_mul (tmul Y 1) h).trans ?_
  have eq : (fun p : E × A => tmul Y (1:A → k) p * (m p : k)) =
      View.push (fun e => (e,x e)) Y := by
    funext ⟨e,b⟩
    rw [View.push_apply,Finset.sum_eq_single e]
    · by_cases a : b = x e
      · simp [m,a]
      · simp [m,a,Ne.symm a]
    · intro i _ hi; simp [hi]
    · simp
  rw [eq]
  exact View.ires_of_push R Y _ (fun _ _ _ g => ⟨g.1,g.2.1⟩)

lemma seen_join (hy : Y ≠ 0) (hv : V.Separates) (hx : V.Has 0 x) (a : Finset Plane) :
    ∀ᶠ u in G, J.toFamily.seen (V ⊔ View.copies a x) Y u ≤
      J.toFamily.seen V Y u + J.center (View.copies a (id:A → A)) u := by
  let H := trivAV_ultra k
  let B := View.copies a (id:A → A)
  have hw : (V ⊔ View.copies a x).Separates := fun _ _ e => hv (fun t => (e t).1)
  have l := (hv.expand_eq_zero _).not.mpr hy
  have r := (hw.expand_eq_zero _).not.mpr hy
  filter_upwards [J.toFamily.view_ires H (copy_join_ires (Family.disc H) Y a hx),
    J.toFamily.view_prod H V B.center Y 1] with u c p
  rw [← WithBot.coe_le_coe,WithBot.coe_add,J.coe_center]
  rw [p,J.toFamily.view_live _ _ l,J.toFamily.view_live _ _ r] at c
  exact c

end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window.Ice
end
