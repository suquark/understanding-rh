module
public import RH.Coefficients.FiniteCuts.Splitting.Halves

/-! Intermediate signals depend on the installed masks. A scene indexes
their possible simultaneous realizations. The same finite system of
inequalities must work on every such realization, at every positive scale. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose
open Transfer

/-- The index type X lists the available starting certificates. -/
structure Catalogue (R L X : Type) [CommRing R] where
  p : ℕ
  label : X → L → R
  tag : X → ℕ
  profile : X → PL

variable {R L X : Type} [CommRing R] {T : Catalogue R L X}
    {p a b : ℕ} {A B C D : LimitSet}

structure Receiver (T : Catalogue R L X) where
  M : Type
  vars : Type
  c : M → L
  U : Bose R M vars
  given : ∀ i, U.Tag T.p (T.tag i) (Signal.C (T.label i ∘ c)) (T.profile i)

def Receiver.extend (r : Receiver T) {W : Type} {B : Bose R r.M W} {e : r.vars → W}
    (h : r.U.Embeds B e) : Receiver T where
  M := r.M
  vars := W
  c := r.c
  U := B
  given i := by simpa only [Signal.rename_C] using h.tag (r.given i)

/-- A single system of linear inequalities, fixed before the receiving
diagram, the label map or the program budget is specified. -/
def Stable (T : Catalogue R L X) (p a : ℕ) (x : L → R) (A : LimitSet) : Prop :=
  ∃ m : Model A, ∀ (r : Receiver T) (t : Base), 0 < t.1 → 0 < t.2 →
    Can r.U (checkAt (Signal.C (x ∘ r.c)) p a (height t) (sectionAt m.P t)ᶜ)

theorem Stable.entry (T : Catalogue R L X) (i : X) :
    Stable T T.p (T.tag i) (T.label i) (low (T.profile i)) := by
  let f := T.profile i
  have eq : ∀ t : ℝ, sectionAt (fun q : Frame => f q.2 ≤ height q.1) (0,t) = low f t := by
    intro t
    simp [low,height,sectionAt]
  refine ⟨⟨_,sublevel f.isPL,eq⟩, fun r t _ _ => On.can ⟨f,r.given i,?_⟩⟩
  intro z hz
  exact (lt_of_not_ge (show ¬ f z ≤ height t from hz)).le

structure Scene (T : Catalogue R L X) where
  fiber : Receiver T → Type 1
  t : ((r : Receiver T) × fiber r) → Base
  Y : ((r : Receiver T) × fiber r) → Type
  V : (q : (r : Receiver T) × fiber r) → Bose R q.1.M (Y q)
  idX : (q : (r : Receiver T) × fiber r) → q.1.vars → Y q
  emb : ∀ q : (r : Receiver T) × fiber r, q.1.U.Embeds (V q) (idX q)
  pos : ∀ q, 0 < (t q).1 ∧ 0 < (t q).2
  run : ∀ (r : Receiver T) (θ : Base), 0 < θ.1 → 0 < θ.2 → ∀ {ε : ℝ}, 0 < ε →
    ∃ (q : fiber r) (k : r.vars → Y ⟨r,q⟩), r.U.Path (V ⟨r,q⟩) k ε ∧ t ⟨r,q⟩ = θ

abbrev Scene.I (S : Scene T) := (r : Receiver T) × S.fiber r

def start (T : Catalogue R L X) : Scene T where
  fiber _ := ULift {θ : Base // 0 < θ.1 ∧ 0 < θ.2}
  t q := q.2.down.1
  Y q := q.1.vars
  V q := q.1.U
  idX _ := id
  emb _ := .refl _
  pos q := q.2.down.2
  run _ θ a b _ he := ⟨⟨⟨θ,a,b⟩⟩,id,.refl _ he.le,rfl⟩

namespace Scene
variable {S : Scene T}

abbrev Val (S : Scene T) := (q : S.I) → Signal R q.1.M (S.Y q)
def old (S : Scene T) (x : L → R) : S.Val := fun q => Signal.C (x ∘ q.1.c)

def center (f : S.Val) := ∀ q, (S.V q).Taps (f q) 0

/-- All the chosen cuts are installed before testing the inequalities.
Certificates for different uses of the same signal can be combined later. -/
structure Valid (S : Scene T) (p a : ℕ) (f : S.Val) (A : LimitSet) : Prop where
  tap : center f
  make : ∃ m : Model A, ∀ q : S.I, Can (S.V q)
    (checkAt (f q) p a (height (S.t q)) (sectionAt m.P (S.t q))ᶜ)

variable {f g : S.Val}

theorem transport {T : Bose R L X} {x : Signal R L X} {Y : Type} {U : Bose R L Y} {i : X → Y}
    {G : ℝ} {H : Set Plane} (h : Can T (checkAt x p a G H)) (e : T.Embeds U i) :
    Can U (checkAt (Signal.rename i x) p a G H) := by
  intro Z V j h' ε he
  obtain ⟨W,F,k,path,good⟩ := h Z V (e.trans h') he
  refine ⟨_,_,_,path,?_⟩
  change On F p a G H (Signal.rename (k ∘ j) (Signal.rename i x))
  rw [Signal.rename_rename]
  exact good

theorem enter (S : Scene T) {x : L → R} (h : Stable T p a x A) : Valid S p a (S.old x) A := by
  obtain ⟨m,c⟩ := h
  refine ⟨fun _ => Taps.center _,m,fun q => ?_⟩
  simpa only [Signal.rename_C,old] using
    transport (c q.1 (S.t q) (S.pos q).1 (S.pos q).2) (S.emb q)

theorem Valid.finish {x : L → R} (h : Valid S p a (S.old x) A) :
    Stable T p a x A := by
  obtain ⟨m,c⟩ := h.make
  refine ⟨m,?_⟩
  intro r t ht hs Y U i e ε he
  obtain ⟨q,k,path,tq⟩ := S.run (r.extend e) t ht hs (half_pos he)
  obtain ⟨Z,F,j,w,ok⟩ := (c ⟨r.extend e,q⟩).run (half_pos he)
  refine ⟨_,_,_,(path.trans w).mono (add_halves _).le,?_⟩
  change On F p a (height (S.t ⟨r.extend e,q⟩)) (sectionAt m.P (S.t ⟨r.extend e,q⟩))ᶜ
    (Signal.rename j (Signal.C (x ∘ r.c))) at ok
  change On F p a (height t) (sectionAt m.P t)ᶜ (Signal.rename _ (Signal.C _))
  rw [Signal.rename_C,tq] at ok
  erw [Signal.rename_C]
  exact ok

theorem Valid.product (ax : Valid S p (a+b) f A) (ay : Valid S p (a+b) g B)
    (lx : Valid S p a f C) (ly : Valid S p b g D) :
    Valid S p (a+b) (f*g) (prodSet A B C D) := by
  refine ⟨fun q => ?_,?_⟩
  · simpa using! Taps.mul (s:=0) (a:=0) (b:=0) (ax.tap q) (ay.tap q)
  obtain ⟨m,h⟩ := ax.make
  obtain ⟨n,k⟩ := ay.make
  obtain ⟨u,w⟩ := lx.make
  obtain ⟨v,l⟩ := ly.make
  obtain ⟨r,z,reg⟩ := assemble m n u v
  refine ⟨z,fun q => ?_⟩
  obtain ⟨A',B',C',D',eq⟩ := reg (S.t q)
  have pos := S.pos q
  rw [← eq,Pi.mul_apply]
  apply Can.product _ pos.1 (by unfold height; linarith [pos.2,pos.1]) (ax.tap q) (ay.tap q)
  · rw [A']; exact h q
  · rw [B']; exact k q
  · rw [C']; exact w q
  · rw [D']; exact l q

theorem Valid.add (ax : Valid S p a f A) (ay : Valid S p a g B) :
    Valid S p a (f+g) (fun t => A t ∪ B t) := by
  obtain ⟨m,h⟩ := ax.make
  obtain ⟨n,k⟩ := ay.make
  have eq : ∀ t, sectionAt (fun q => m.P q ∨ n.P q) (0,t) = A t ∪ B t := by
    intro t; rw [← m.exactAt t,← n.exactAt t]; rfl
  refine ⟨fun q => (ax.tap q).add (ay.tap q),⟨_,m.poly.either n.poly,eq⟩,fun q => ?_⟩
  apply ((h q).both (k q)).map
  intro Y U i ok
  change On U p a (height (S.t q)) (sectionAt m.P (S.t q) ∪ sectionAt n.P (S.t q))ᶜ
    (Signal.rename i (f q+g q))
  rw [map_add,compl_union]
  exact (On.mono ok.1 inter_subset_left).add (On.mono ok.2 inter_subset_right)

theorem Valid.meet (ax : Valid S p a f A) (bx : Valid S p a f B) :
    Valid S p a f (fun t => A t ∩ B t) := by
  obtain ⟨m,h⟩ := ax.make
  obtain ⟨n,k⟩ := bx.make
  have eq : ∀ t, sectionAt (fun q => m.P q ∧ n.P q) (0,t) = A t ∩ B t := by
    intro t; rw [← m.exactAt t,← n.exactAt t]; rfl
  refine ⟨ax.tap,⟨_,m.poly.both n.poly,eq⟩,fun q => ?_⟩
  apply ((h q).both (k q)).map
  intro Y U i ok
  change On U p a (height (S.t q)) (sectionAt m.P (S.t q) ∩ sectionAt n.P (S.t q))ᶜ
    (Signal.rename i (f q))
  rw [compl_inter]
  exact On.union ok.1 ok.2

end Scene
end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
