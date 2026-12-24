import Supplement.Sector.TicketInput
import Mathlib.Logic.Encodable.Pi

/- Complete the list of observed labels to the full product of possible
   local colors. Incompatible combinations have coefficient zero. -/
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Certified Certified.Watch OneTarget ExactPrice
namespace TicketInput
namespace Placed
variable {L : Type} [Fintype L] (p : Placed L)

def shade (i : ↥p.sites) := Finset.univ.image (p.color i.1)
abbrev Space := ∀ i : ↥p.sites, ↥(p.shade i)

def paint (x : L) : p.Space := fun i =>
  ⟨p.color i.val x, Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩

def indices : Fin p.sites.card ≃ ↥p.sites :=
  (finCongr (Fintype.card_coe p.sites).symm).trans Encodable.fintypeEquivFin.symm

def slots : Fin (Fintype.card p.Space) ≃ p.Space :=
  letI : Encodable p.Space := Encodable.ofEquiv _
    (Equiv.piEquivSubtypeSigma (↥p.sites) (fun i => ↥(p.shade i)))
  Encodable.fintypeEquivFin.symm

def code (w : L → ℤ) : RawCode where
  n := Fintype.card p.Space
  m := p.sites.card
  site i := (p.indices i).val
  color i j := (p.slots j (p.indices i)).val
  coeff j := (∑ x, if p.paint x = p.slots j then w x else 0 : ℤ)
  ok := by
    constructor
    · intro x y h
      apply p.slots.injective
      funext i
      obtain ⟨a,rfl⟩ := p.indices.surjective i
      exact Subtype.ext (h a)
    · intro _ f
      refine ⟨p.slots.symm (fun i => p.slots (f (p.indices.symm i)) i),?_⟩
      intro i
      simp

theorem site_inj : Function.Injective Survey.site := by
  intro g h e
  funext i
  have hi : (g i : ℝ) = (h i : ℝ) := congrArg (fun u : Plane => u i) e
  exact_mod_cast hi

variable {X : Type} (V : View Plane X) (e : L ≃ X)

/-- An assignment can be numbered differently in the mathematical view. -/
def Same : Prop :=
  ∀ u x y, V.rel u (e x) (e y) ↔ ∀ g ∈ p.sites, Survey.site g = u → p.color g x = p.color g y

noncomputable def gather (x : V.Space) : p.Space :=
  fun g => p.paint (e.symm (x (Survey.site g.1)).out) g

variable {p V e} (h : p.Same V e)
include h

lemma gather_iff (u : Plane) (x y : V.Space) :
    x u = y u ↔ ∀ i : ↥p.sites, Survey.site i.val = u →
      p.gather V e x i = p.gather V e y i := by
  have eq : x u = y u ↔ V.rel u (x u).out (y u).out := by
    change x u = y u ↔ (V.setoid u).r (x u).out (y u).out
    rw [← Quotient.eq, Quotient.out_eq, Quotient.out_eq]
  have q := h u (e.symm (x u).out) (e.symm (y u).out)
  rw [e.apply_symm_apply,e.apply_symm_apply] at q
  rw [eq,q]
  constructor
  · rintro ok i rfl
    exact Subtype.ext (ok i.val i.property rfl)
  · rintro ok g hg rfl
    exact congrArg Subtype.val (ok ⟨g,hg⟩ rfl)

lemma gather_at (i : ↥p.sites) (a : L) :
    p.gather V e (V.encode (e a)) i = p.paint a i := by
  let u := Survey.site i.val
  let b := (V.encode (e a) u).out
  have same : V.rel u b (e a) := Quotient.exact (Quotient.out_eq (V.encode (e a) u))
  have eq := h u (e.symm b) a
  rw [e.apply_symm_apply] at eq
  exact Subtype.ext ((eq.mp same) i.val i.property rfl)

lemma gather_bijective [Nonempty L] : Function.Bijective (p.gather V e) := by
  classical
  constructor
  · intro x y ok
    funext u
    exact (gather_iff h u x y).mpr (fun i _ => congrFun ok i)
  · intro y
    have avail (i : ↥p.sites) : ∃ a, p.paint a i = y i := by
      obtain ⟨a,_,eq⟩ := Finset.mem_image.mp (y i).property
      exact ⟨a,Subtype.ext eq⟩
    choose a ha using avail
    let d (i : ↥p.sites) := Survey.site i.val
    let f := Function.extend d a (fun _ => Classical.arbitrary L)
    have hd : Function.Injective d := fun _ _ q => Subtype.ext (site_inj q)
    refine ⟨fun u => V.encode (e (f u)) u, ?_⟩
    funext i
    have eq : p.gather V e (fun u => V.encode (e (f u)) u) i =
        p.gather V e (V.encode (e (f (d i)))) i := rfl
    rw [eq,gather_at h,show f (d i) = a i from hd.extend_apply ..,ha]

variable {K : Subfield ℂ}

/-- All real positions are used only in this correspondence proof. -/
lemma code_ok [Finite X] (u : ℚ ≃+* K) (w : L → ℤ) (z : X → K)
    (hz : ∀ x, (w x : K) = z (e x)) :
    RationalRead.seen u (p.code w) = seen V z := by
  classical
  rw [RationalRead.seen, Watch.place, RawCode.obj, ←Raw.map_obj]
  apply Raw.obj_eq.mpr
  by_cases hL : Nonempty L
  · let g : V.Space ≃ p.Space := Equiv.ofBijective _ (gather_bijective h)
    let f := p.slots.trans g.symm
    refine .inl ⟨f,?_,?_⟩
    · intro a i j he
      apply (gather_iff h a (f i) (f j)).mpr
      intro s hs
      change g (g.symm (p.slots i)) s = g (g.symm (p.slots j)) s
      rw [g.apply_symm_apply,g.apply_symm_apply]
      obtain ⟨r,rfl⟩ := p.indices.surjective s
      exact Subtype.ext (he (p.indices r).val hs r rfl)
    · intro i
      let _ := Fintype.ofFinite X
      change u ((↑(∑ x, if p.paint x = p.slots i then w x else 0 : ℤ)) : ℚ) = V.expand z (f i)
      rw [map_intCast,Int.cast_sum,View.expand,View.push_apply]
      refine Fintype.sum_equiv e _ _ ?_
      intro x
      have obs : g (V.encode (e x)) = p.paint x := funext fun j => gather_at h j x
      have eq : p.paint x = p.slots i ↔ V.encode (e x) = f i := by
        rw [← g.injective.eq_iff (a:=V.encode (e x)),obs]
        change _ ↔ _ = g (g.symm (p.slots i))
        rw [g.apply_symm_apply]
      simp only [eq,Int.cast_ite,Int.cast_zero,hz]
  · let _ : IsEmpty L := not_nonempty_iff.mp hL
    have zero : z = 0 := funext fun x => isEmptyElim (e.symm x)
    refine .inr ⟨?_,?_⟩
    · funext i
      change u ((↑(∑ x, if p.paint x = p.slots i then w x else 0 : ℤ)) : ℚ) = 0
      simp
    · change V.expand z = 0
      rw [zero,V.expand_zero]

end Placed
end TicketInput
