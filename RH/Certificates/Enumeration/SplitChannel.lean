-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Certificates.Commands.CodeCover
public import RH.Certificates.Unified.LogPages

/-! A global entry has no local identifier. For a place-specific price
compare the prime set, original integer tensor, mass, rate and selected prime. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified
open Certified Certified.Watch
namespace ExactPrice.Names
open Filter Algebraic
variable {K : Subfield ℂ} [NumberField K]

abbrev Channel := Option (Finset Nat.Primes × RawCode × ℕ × ℚ × Nat.Primes)
abbrev Address (K : Subfield ℂ) := Option (Finset Nat.Primes × GridObj K × ℕ × ℚ × Nat.Primes)

def channels : Channel → Channel → Bool
  | none,none => true
  | some (s,x,r,q,p), some (t,y,b,l,v) =>
      decide (s = t) && x.equal y && decide (r = b) && decide (q = l) && decide (p = v)
  | _,_ => false

noncomputable def address (w : ℚ ≃+* K) : Channel → Address K
  | none => none
  | some (s,x,r,q,p) => some (s,x.obj w,r,q,p)

omit [NumberField K] in
theorem channels_iff (w : ℚ ≃+* K) (a b : Channel) :
    channels a b = true ↔ address w a = address w b := by
  match a,b with
  | none,none | none,some (_,_,_,_,_) | some (_,_,_,_,_),none => simp [channels,address]
  | some (s,x,r,q,p),some (t,y,b,l,v) =>
    simp only [channels,Bool.and_eq_true,decide_eq_true_eq,address,Option.some.injEq,
      Prod.mk.injEq,RawCode.equal_iff x y w,and_assoc]

noncomputable def addr : Algebraic.Key K → Address K
  | .inl _ => none
  | .inr ⟨d,v,_⟩ => some (d.primes.image FinPlace.resPrime,d.val.2.1,d.mass,d.rate,v.val.resPrime)

def objOf : Algebraic.Key K → Obj K Plane
  | .inl x => x
  | .inr ⟨_,_,x⟩ => x

theorem named {a b : Algebraic.Key K} : addr a = addr b ∧ objOf a = objOf b ↔ a = b := by
  refine ⟨fun h => ?_,fun e => by subst b; exact ⟨rfl,rfl⟩⟩
  rcases a with x|⟨d,v,x⟩ <;> rcases b with y|⟨e,t,y⟩
  · exact congrArg Sum.inl h.2
  · cases h.1
  · cases h.1
  have z := Option.some.inj h.1
  obtain ⟨p,l,m,q,u⟩ := (show d.primes.image FinPlace.resPrime = e.primes.image FinPlace.resPrime ∧
      d.val.2.1 = e.val.2.1 ∧ d.mass = e.mass ∧ d.rate = e.rate ∧ v.val.resPrime = t.val.resPrime from by
    simpa only [Prod.mk.injEq] using z)
  have pj : Function.Injective (@FinPlace.resPrime K _ _) := fun _ _ eq =>
    FinPlace.ext_prime (congrArg Subtype.val eq)
  have same : d = e := Unified.Task.ext (Prod.ext (Finset.image_injective pj p) (Prod.ext l m)) q
  subst e
  have same' : v = t := Subtype.ext (pj u)
  subst t
  have hg : x = y := h.2
  rw [hg]

end ExactPrice.Names
end
