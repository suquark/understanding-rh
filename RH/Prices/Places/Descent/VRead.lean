module
public import RH.Prices.Places.Descent.VForm
import Mathlib.Tactic.Linarith
@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window
open Filter Real
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice Envelope
open scoped Classical
variable {k S X Y : Type} [Field k] {v : AbsoluteValue k ℝ}
    {Ω : Type*} {G : Filter Ω}
    {F : Ω → Live k S → ℝ}

namespace ProductKernel
variable (h : ProductKernel G v F)
include h

lemma unit : ∀ᶠ u in G, F u 1 = 0 := by
  filter_upwards [h.mul 1 1] with u e
  rw [one_mul] at e
  linarith

lemma times (x : Live k S) (n : ℕ) : ∀ᶠ u in G, F u (x^n) = n*F u x := by
  induction n with
  | zero => simpa using h.unit
  | succ n ih =>
    filter_upwards [ih,h.mul (x^n) x] with u a b
    rw [pow_succ,b,a,Nat.cast_succ,add_mul,one_mul]

lemma contract [Fintype X] [Finite Y] {L : Layout S X} {M : Layout S Y} {T : X → k}
    {U : Y → k} {f : X × Y → k} (pure : (L.prod M).Pure f) (small : ∀ i, v (f i) ≤ 1)
    (eq : ∀ y, U y = ∑ i, T i * f (i,y)) :
    ∀ᶠ u in G, read (F u) M U ≤ read (F u) L T := by
  by_cases hu : U = 0
  · simp [hu]
  have ht : T ≠ 0 := by
    intro e
    exact hu (by ext; simp [eq,e])
  filter_upwards [h.kernel (.intro L M T U ht hu f pure small eq)] with u r
  simpa only [read_of M hu,read_of L ht,WithBot.coe_le_coe] using r

variable [Finite X] [Finite Y]

lemma tensor (L : Layout S X) (M : Layout S Y) (T : X → k) (U : Y → k) :
    ∀ᶠ u in G, read (F u) (L.prod M) (tmul T U) = read (F u) L T + read (F u) M U := by
  by_cases ht : T = 0
  · have e : tmul T U = 0 := by ext; simp [tmul_apply,ht]
    rw [e]; simp [ht]
  by_cases hu : U = 0
  · have e : tmul T U = 0 := by ext; simp [tmul_apply,hu]
    rw [e]; simp [hu]
  filter_upwards [h.mul (Live.of L T ht) (Live.of M U hu)] with u a
  rw [read_of _ (Live.prod_ne ht hu),← Live.of_mul _ _ ht hu,a,WithBot.coe_add,read_of _ ht,read_of _ hu]

lemma pull {L : Layout S X} {M : Layout S Y} (T : X → k)
    {f : Y → X} (e : M.Local L f) :
    ∀ᶠ u in G, read (F u) M (T ∘ f) ≤ read (F u) L T := by
  let := Fintype.ofFinite X
  refine h.contract (Layout.pure_eq (L.local_fst M) (e.comp (L.local_snd M))) ?_ ?_
  · intro i; split <;> simp
  · intro i
    simp [mul_ite]

lemma sum_out [Fintype Y] (L : Layout S X) (M : Layout S Y) (T : X × Y → k) :
    ∀ᶠ u in G, read (F u) L (fun x => ∑ y, T (x,y)) ≤ read (F u) (L.prod M) T := by
  let := Fintype.ofFinite X
  have pr : ((L.prod M).prod L).Local L (fun p => p.1.1) := fun _ _ _ e => e.1.1
  refine h.contract (Layout.pure_eq pr ((L.prod M).local_snd L)) ?_ ?_
  · intro i; split <;> simp
  · intro i
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    simp [mul_ite]

end ProductKernel
end OAI.NumberTheory.ExtendedRiemannHypothesis.PriceDescent.Window
end
