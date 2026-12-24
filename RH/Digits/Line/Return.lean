module
public import RH.Digits.Line.Partial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Returning a translated letter on a wire between the endpoints. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis PriceDescent.Window
open Filter Real
open scoped Classical RealInnerProductSpace
namespace UniformDigits.Line

open Schanuel TensorPrice Certified.Watch Direct
variable {k E F G : Type} [Field k] [Finite E] [Nonempty E]
  {V : View Plane E} {ν : Filter (Obj k Plane → ℝ)}

def start (V : View Plane E) (d : Plane) (G : Type) : View Plane (E × G) :=
  V.prod (edge d d G)

omit [Finite E] [Nonempty E] in
lemma initial (V : View Plane E) (d : Plane) :
    (start V d G).Holds d Prod.snd :=
  View.Has.holds (fun _ _ f => f.2 (Finset.mem_insert_self ..))

omit [Finite E] [Nonempty E] in
lemma live {V : View Plane E} (hv : V.Separates) (d : Plane) :
    (start V d G).Separates := fun _ _ e => Prod.ext
  (hv fun s => (e s).1) ((separated d d G) fun s => (e s).2)

variable [AddCommGroup G]
def total (x : E → G) (i : E × G) := i.2 + x i.1

def both (V : View Plane E) (d a b : Plane) (x : E → G) : View Plane (E × G) :=
  (start V d G ⊔ View.copy a (total x)) ⊔ View.copy b (total x)

omit [Finite E] [Nonempty E] [AddCommGroup G] in
lemma across {W : View Plane E} {x : E → G} {d e : Plane} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (l : W.Holds (point d e a) x) (r : W.Holds (point d (-e) b) x) :
    W.Holds d x := by
  rcases ha.eq_or_lt with h|h
  · simpa [←h] using l
  have ab : 0 < a+b := by positivity
  have co : b/(a+b)+a/(a+b) = 1 := by field_simp; ring
  have eq : (b/(a+b)) • point d e a + (a/(a+b)) • point d (-e) b = d := by
    simp only [point,smul_add,smul_neg,smul_smul]
    rw [add_add_add_comm,←add_smul,co,one_smul,
      show b/(a+b)*a = a/(a+b)*b by ring,add_neg_cancel,add_zero]
  rw [←eq]
  exact l.segment r (by positivity) (by positivity) co


/-- The output at the midpoint and the letter shared by the endpoints
factor as a product, since translation of the extra letter is a permutation. -/
theorem deduct [Finite G] (R : Width.Reading ν) (hv : V.Separates) (d e : Plane)
    (x : E → G) {l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r)
    {δ : ℝ} (hd : 0 < δ) :
    let A := point d e l
    let B := point d (-e) r
    ∀ᶠ p in ν, seat p (V ⊔ View.copy d x) + dist A B * log (Nat.card G) ≤
      seat p (both V d A B x) + δ := by
  intro A B
  let T := both V d A B x
  have left : T.Holds A (total x) := (label _).mono (le_sup_right.trans le_sup_left)
  have right : T.Holds B (total x) := (label _).mono le_sup_right
  have h := across hl hr left right
  have i : T.Holds d Prod.snd := (initial V d).mono (le_sup_left.trans le_sup_left)
  have read : T.Holds d (x ∘ Prod.fst) := by
    simpa only [total,add_sub_cancel_left,Function.comp_def] using h.map₂ i (· - ·)
  let Y := V ⊔ View.copy d x
  let out := Y.prod (edge A B G)
  let in' := T ⊔ View.copy d (x ∘ Prod.fst)
  let f : E × G ≃ E × G :=
    ⟨fun j => (j.1,total x j),fun z => (z.1,z.2 - x z.1),
     fun j => Prod.ext rfl (add_sub_cancel_right _ _),
     fun z => Prod.ext rfl (sub_add_cancel _ _)⟩
  have mono : out.comap f ≤ in' := by
    intro p y z g
    exact ⟨⟨g.1.1.1.1,fun e => g.2 e⟩,fun h => by
      rcases Finset.mem_insert.mp h with eq|eq
      · exact g.1.1.2 eq
      · exact g.1.2 (Finset.mem_singleton.mp eq)⟩
  have take : in'.IRes (⊤ : Subring k) 1 out 1 :=
    View.ires_equiv _ f mono (fun _ => rfl)
  filter_upwards [held R read T le_rfl (half_pos hd),raw R take.res,
    seat_prod R Y _ (hv.mono le_sup_left) (separated A B G),
    wire R A B G (half_pos hd)] with p keep le mul w
  have lower : seat p out ≤ seat p in' :=
    mul_le_mul_of_nonneg_right le (log_nonneg (by norm_num))
  change seat p out = _ at mul
  change seat p in' ≤ seat p T + _ at keep
  change seat p Y + _ ≤ seat p T + _
  linarith only [lower,mul,keep,(abs_le.mp w).1]

end UniformDigits.Line
end
