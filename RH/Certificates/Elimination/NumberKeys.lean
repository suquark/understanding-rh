module
public import RH.Certificates.Elimination.LogNames

/-! A change of names preserves both the list of occurrences and
the feasibility test. To transfer an assignment to a larger set of
names, set all the extra entries to zero. -/
@[expose] public section
namespace ExactPrice
variable {X Y Z : Type*}

theorem Lin.rename_vars (f : X → Y) (a : Lin X) :
    (a.rename f).vars = a.vars.map f := by
  induction a <;> simp_all [rename,vars]

namespace Test

theorem rename_vars (f : X → Y) (a : Test X) :
    (a.rename f).vars = a.vars.map f := by
  induction a <;> simp_all [rename,vars,Lin.rename_vars]

theorem reject_on [DecidableEq Y] [DecidableEq Z] (t : Test X) (f : X → Y)
    (u : Y → Z) (hu : Function.Injective u) :
    (t.rename f).reject = (t.rename (u ∘ f)).reject := by
  apply Bool.eq_iff_iff.mpr
  rw [reject_iff,reject_iff]
  constructor
  · intro h x hx
    rw [rename_ok] at hx
    exact h (x ∘ u) ((rename_ok ..).mpr hx)
  · intro h x hx
    have e : Function.extend u x (fun _ => 0) ∘ u = x :=
      funext fun i => hu.extend_apply x (fun _ => 0) i
    apply h (Function.extend u x (fun _ => 0))
    rw [rename_ok,←Function.comp_assoc,e]
    exact (rename_ok ..).mp hx

end Test
end ExactPrice
