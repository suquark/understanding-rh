import Supplement.Sector.TicketInput
import RH.Digits.Assembly.WholeTable
import Supplement.Sector.Enumeration

/-! A site can occur in several copies. At such a site the colour records
all the active entries, in their original order. Inactive entries are
padded with zero independently of the label. -/
open OAI.NumberTheory.Transcendence Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open Certified Certified.Watch OneTarget

namespace TicketInput.Placed
variable {L M A I : Type} {p q : Placed L} {V W : View Plane L}

def pull (p : Placed L) (f : M → L) : Placed M where
  sites := p.sites
  color g x := p.color g (f x)

theorem Names.pull (hp : p.Names V) (f : M → L) : (p.pull f).Names (V.comap f) :=
  fun u x y => hp u (f x) (f y)

def atSite (p : Placed L) (g : Grid) (x : L) := if g ∈ p.sites then p.color g x else 0

theorem atSite_eq (g : Grid) (x y : L) :
    p.atSite g x = p.atSite g y ↔ (g ∈ p.sites → p.color g x = p.color g y) := by
  unfold atSite
  split <;> simp_all

def both (p q : Placed L) : Placed L where
  sites := p.sites ∪ q.sites
  color g x := Encodable.encode (p.atSite g x, q.atSite g x)

theorem Names.both (hp : p.Names V) (hq : q.Names W) : (p.both q).Names (V ⊔ W) := by
  intro u x y
  simp only [View.rel_sup, hp u x y, hq u x y, Placed.both, Finset.mem_union,
    Encodable.encode_injective.eq_iff, Prod.mk.injEq, atSite_eq]
  exact ⟨fun h g _ e => ⟨fun m => h.1 g m e, fun m => h.2 g m e⟩,
    fun h => ⟨fun g m e => (h g (.inl m) e).1 m, fun g m e => (h g (.inr m) e).2 m⟩⟩

variable [Fintype I] [Encodable I]

def collect (p : I → Placed L) : Placed L where
  sites := Finset.univ.biUnion fun i => (p i).sites
  color g x := Encodable.encode (fun i => (p i).atSite g x)

theorem names_collect {p : I → Placed L} {V : I → View Plane L}
    (h : ∀ i, (p i).Names (V i)) : (collect p).Names (View.join V) := by
  intro u x y
  simp only [View.rel_join, fun i => h i u x y, collect, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Encodable.encode_injective.eq_iff, funext_iff, atSite_eq]
  exact ⟨fun a g _ e i m => a i g m e, fun a i g m e => a g ⟨i,m⟩ e i m⟩

def copies [Encodable A] (s : Finset Grid) (f : L → A) : Placed L where
  sites := s
  color _ x := Encodable.encode (f x)

def single [Encodable A] (g : Grid) (f : L → A) : Placed L := copies {g} f

open scoped Classical in
noncomputable def realSites (s : Finset Grid) : Finset Plane := s.image Survey.site

theorem names_copies [Encodable A] {s : Finset Grid} {S : Finset Plane}
    (e : realSites s = S) (f : L → A) : (copies s f).Names (View.copies S f) := by
  subst S
  intro u x y
  simp only [View.rel_copies, realSites, Finset.mem_image, copies, Encodable.encode_injective.eq_iff]
  exact ⟨fun h g m t => h ⟨g,m,t⟩, fun h ⟨g,m,t⟩ => h g m t⟩

theorem names_single [Encodable A] {g : Grid} {s : Plane}
    (e : Survey.site g = s) (f : L → A) : (single g f).Names (View.copy s f) := by
  subst s
  intro u x y
  simp only [View.rel_copy, single, copies, Finset.mem_singleton, forall_eq,
    Encodable.encode_injective.eq_iff]
  exact ⟨fun h t => h t.symm, fun h t => h t.symm⟩

end TicketInput.Placed
