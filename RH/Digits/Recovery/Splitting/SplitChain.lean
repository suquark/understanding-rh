module
public import RH.Digits.Recovery.Splitting.SplitOperation

/-! The second subtree starts with the table left by the first subtree.
Its input is the second coordinate of the gate, pulled along the first
subtree's projection. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.IntegerPad
open Birth

variable {A : Type}

def chain (gate : Program (ℤ × ℤ)) (left right : Program A)
    (combine : A → A → A) : Program A :=
  fun d z =>
    let r := gate d z
    let u := left r.data (fun t => (r.value t).1)
    let v := right u.data (fun t => (r.value (u.old t)).2)
    ⟨v.E,v.data,r.old ∘ u.old ∘ v.old,
      fun t => combine (u.value (v.old t)) (v.value t)⟩

variable {S T M N : State} {f : Hom S T} {g : Hom T M} {h : Hom M N}

theorem chain_ok {gate : Program (ℤ × ℤ)} {left right : Program A}
    {x : S.E → ℤ} {y : T.E → ℤ × ℤ} {u : M.E → A} {v : N.E → A}
    (split : Produces gate x f y)
    (a : Produces left (fun e => (y e).1) g u)
    (b : Produces right (fun e => (y (g e)).2) h v)
    (combine : A → A → A) :
    Produces (chain gate left right combine) x (f.trans (g.trans h))
      (fun e => combine (u (h e)) (v e)) := by
  intro X d i z disp exact_input
  let r := gate d z
  obtain ⟨j,view,p,q⟩ := split d i z disp exact_input
  let t := left r.data (fun t => (r.value t).1)
  obtain ⟨k,shown,s,w⟩ := a r.data j (fun t => (r.value t).1) view
    (fun e => congrArg Prod.fst (q e))
  have value (e : M.E) : (r.value (t.old (k e))).2 = (y (g e)).2 := by
    have e' : t.old (k e) = j (g e) := s e
    rw [e']
    exact congrArg Prod.snd (q _)
  let l := right t.data (fun t' => (r.value (t.old t')).2)
  obtain ⟨a',seen,m,c⟩ := b t.data k (fun t' => (r.value (t.old t')).2) shown value
  have end_eq (e : N.E) : l.old (a' e) = k (h e) := m e
  refine ⟨a',seen,?_,?_⟩
  · intro e
    change r.old (t.old (l.old (a' e))) = i (f (g (h e)))
    rw [end_eq,show t.old (k (h e)) = j (g (h e)) from s _]
    exact p _
  · intro e
    change combine (t.value (l.old (a' e))) (l.value (a' e)) = _
    rw [end_eq]
    exact congrArg₂ combine (w _) (c _)

def unit (f : ℤ → A) : Program A := fun d x => ⟨_,d,id,f ∘ x⟩

theorem unit_ok (f : ℤ → A) (x : S.E → ℤ) :
    Produces (unit f) x (Hom.id S) (f ∘ x) := by
  intro X d u z disp same
  exact ⟨u,disp,fun _ => rfl,fun e => congrArg f (same e)⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.IntegerPad
end
