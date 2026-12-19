module
public import RH.Coefficients.FiniteCuts.Splitting.Scene

/-! Append a linear cut. At positive slack its threshold is d*t+e.
At zero slack the closed sides of the intended line are recovered.
This includes all cuts through the origin. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose
open Transfer
variable {R L X : Type} [CommRing R] {T : Catalogue R L X}
    {p a b : ℕ} {A B C D : LimitSet}

namespace Scene
variable {S S' : Scene T} {f g u v : S.Val} {m : ℕ}

structure Line where
  n : Plane
  d : ℝ
  nonneg : 0 ≤ d

def line (S : Scene T) (l : Line) (q : S.I) : Cut :=
  ⟨l.n,l.d*(S.t q).2+(S.t q).1,
    add_pos_of_nonneg_of_pos (mul_nonneg l.nonneg (S.pos q).2.le) (S.pos q).1⟩

structure Refines (S' S : Scene T) where
  prev : ∀ r, S'.fiber r → S.fiber r
  j : (q : S'.I) → S.Y ⟨q.1,prev q.1 q.2⟩ → S'.Y q
  env : ∀ q : S'.I, (S.V ⟨q.1,prev q.1 q.2⟩).Embeds (S'.V q) (j q)
  base : ∀ q : S'.I, S'.t q = S.t ⟨q.1,prev q.1 q.2⟩

namespace Refines

abbrev back (h : Refines S' S) (q : S'.I) : S.I := ⟨q.1,h.prev q.1 q.2⟩

def lift (h : Refines S' S) (f : S.Val) : S'.Val :=
  fun q => Signal.rename (h.j q) (f (h.back q))

theorem valid (h : Refines S' S) (ax : Valid S p a f A) : Valid S' p a (h.lift f) A := by
  obtain ⟨M,k⟩ := ax.make
  refine ⟨fun q => (h.env q).taps (ax.tap _),M,fun q => ?_⟩
  rw [h.base q]
  exact transport (k _) (h.env q)

theorem add (h : Refines S' S) (x y : S.Val) :
    h.lift (x+y) = h.lift x + h.lift y := by
  funext q
  exact map_add (Signal.rename _) _ _

theorem mul (h : Refines S' S) (x y : S.Val) :
    h.lift (x*y) = h.lift x * h.lift y := by
  funext q
  exact map_mul (Signal.rename _) _ _

end Refines

structure CutData (S : Scene T) (p m : ℕ) (l : Line) (f : S.Val) (r : Receiver T) where
  q : S.fiber r
  Y : Type
  V : Bose R r.M Y
  j : S.Y ⟨r,q⟩ → Y
  emb : (S.V ⟨r,q⟩).Embeds V j
  u : Signal R r.M Y
  v : Signal R r.M Y
  lo : V.Taps u 0
  hi : V.Taps v 0
  parts : Halves V p m (height (S.t ⟨r,q⟩)) (S.line l ⟨r,q⟩)
    (Signal.rename j (f ⟨r,q⟩)) u v

def extend (p m : ℕ) (l : Line) (hf : center f) : Scene T where
  fiber := CutData S p m l f
  t q := S.t ⟨q.1,q.2.q⟩
  Y q := q.2.Y
  V q := q.2.V
  idX q := q.2.j ∘ S.idX ⟨q.1,q.2.q⟩
  emb q := (S.emb _).trans q.2.emb
  pos _ := S.pos _
  run r θ ht hs ε he := by
    obtain ⟨q,k,path,eq⟩ := S.run r θ ht hs (half_pos he)
    have hg : 0 < height (S.t ⟨r,q⟩) := by rw [eq]; unfold height; linarith
    obtain ⟨Y,V,j',u,v,ph,tu,tv,parts⟩ :=
      bisect (hf ⟨r,q⟩) p m (S.line l ⟨r,q⟩) hg (half_pos he)
    exact ⟨⟨q,Y,V,j',ph.embeds,u,v,tu,tv,parts⟩,j' ∘ k,
      (path.trans ph).mono (add_halves _).le,eq⟩

structure Division (S : Scene T) (p m : ℕ) (l : Line) (f u v : S.Val) : Prop where
  lo : center u
  hi : center v
  sides : ∀ q, Halves (S.V q) p m (height (S.t q)) (S.line l q) (f q) (u q) (v q)

theorem installLine (p m : ℕ) (l : Line) (hf : center f) :
    ∃ (U : Scene T) (h : Refines U S) (a b : U.Val),
      Division U p m l (h.lift f) a b := by
  let U := extend p m l hf
  let h : Refines U S := ⟨fun _ q => q.q, fun q => q.2.j, fun q => q.2.emb,
    fun _ => rfl⟩
  exact ⟨U,h,fun q => q.2.u,fun q => q.2.v,fun q => q.2.lo,fun q => q.2.hi,fun q => q.2.parts⟩

variable {l : Line}

theorem Refines.division (h : Refines S' S) (c : Division S p m l f u v) :
    Division S' p m l (h.lift f) (h.lift u) (h.lift v) := by
  refine ⟨fun q => (h.env _).taps (c.lo _),fun q => (h.env _).taps (c.hi _),?_⟩
  intro q
  have eq : S'.line l q = S.line l (h.back q) := by
    simp only [line,h.base q]
  rw [eq,h.base q]
  exact (c.sides _).rename (h.env q)

theorem Division.sum (c : Division S p m l f u v) : u + v = f :=
  funext fun q => (c.sides q).sum


end Scene
end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
