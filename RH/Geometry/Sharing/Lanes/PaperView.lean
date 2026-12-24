-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Geometry.Sharing.Bounds.PaperTotal
public import RH.Prices.Views.Push

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope.Setting
open Filter Topology Real
open scoped Classical
namespace Certified.Watch
variable {K : Type} [Field K] (Z : Kit K)

abbrev seen {X : Type} [Finite X] (V : View Plane X) (T : X → K) : Obj K Plane :=
  (Raw.of V.layout (V.expand T)).obj

/-- The observation tuple of a shared letter is the raw diagonal itself.
The map forgets the trivial observations outside the sites. -/
lemma seen_copies (K : Type) [Field K] {s : Finset Plane} (hs : s.Nonempty)
    (A : Type) [Finite A] :
    seen (View.copies s (id : A → A)) (1 : A → K) = Width.tag K s A := by
  let V := View.copies s (id : A → A)
  obtain ⟨o,ho⟩ := hs
  let u : ↥s := ⟨o,ho⟩
  let g : V.Space → ↥s → A := fun y i => (y i.val).out
  have loc (i : ↥s) (y : V.Space) :
      V.layout.rel i.val (V.encode (g y i)) y := Quotient.out_eq _
  have enc (a : A) (i : ↥s) : g (V.encode a) i = a :=
    ((V.rel_layout_encode ..).mp (loc i (V.encode a))) i.property
  have inj : Function.Injective g := by
    intro y z h
    funext v
    by_cases hv : v ∈ s
    · let i : ↥s := ⟨v,hv⟩
      exact ((show V.encode (g y i) v = y v from loc i y).symm.trans
        (congrArg (fun a => V.encode a v) (congrFun h i))).trans (loc i z)
    exact Quotient.inductionOn₂ (y v) (z v) fun _ _ => Quotient.sound
      (show V.rel v _ _ from fun hv' => (hv hv').elim)
  have sur : Function.Surjective g := by
    intro f
    let y : V.Space := fun v => V.encode (if h : v ∈ s then f ⟨v,h⟩ else f u) v
    refine ⟨y,funext fun i => ?_⟩
    change (V.encode _ i.val).out = _
    rw [dite_eq_left i.property]
    exact enc _ i
  have sep : V.Separates := fun _ _ h => (h o) ho
  refine Raw.obj_eq.mpr (.inl ⟨Equiv.ofBijective g ⟨inj,sur⟩,?_,?_⟩)
  · intro v y z h i hi
    subst v
    exact congrArg Quotient.out (show y i.val = z i.val from h)
  intro y
  change V.expand (1 : A → K) y = shared ↥s A K (g y)
  by_cases h : ∀ i j, g y i = g y j
  · have eq : y = V.encode (g y u) := inj (funext fun i =>
      (h i u).trans (enc _ i).symm)
    rw [shared,ite_eq_left h,eq,sep.expand_encode]
    rfl
  rw [shared,ite_eq_right h,V.expand_of_notMem]
  rintro ⟨a,rfl⟩
  exact h (fun i j => (enc a i).trans (enc a j).symm)

end Certified.Watch
end
