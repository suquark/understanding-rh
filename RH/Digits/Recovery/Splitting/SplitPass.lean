module
public import RH.Digits.Recovery.Splitting.SplitPulse
public import RH.Digits.Recovery.Circuits.Square

/-! A pass reads a finite signal on the old labels. It produces a
new label table, a projection to the old labels and a new signal.
Composing passes uses the projection to transport earlier answers. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.IntegerPad
open DigitLabels Birth

abbrev Pass (A B : Type) := ∀ {X : Type}, Data X → (X → A) → Output X B

namespace Pass
variable {A B C D R : Type} {X Y Z : Type} {S T U : State}

def single (f : A → B) : Pass A B := fun d s => ⟨_,d,id,f ∘ s⟩

def read (p : Pass A B) (f : C → A) : Pass C B := fun d s => p d (f ∘ s)

def write (p : Pass A B) (f : B → C) : Pass A C := fun d s =>
  let u := p d s
  ⟨u.E,u.data,u.old,f ∘ u.value⟩

def follow (p : Pass A B) (q : Pass C D) (send : A → B → C) (save : B → D → R) :
    Pass A R := fun d s =>
  let t := p d s
  let u := q t.data (fun x => send (s (t.old x)) (t.value x))
  ⟨u.E,u.data,t.old ∘ u.old,fun e => save (t.value (u.old e)) (u.value e)⟩

def Gives (p : Pass A B) (a : S.E → A) (f : Hom S T) (b : T.E → B) : Prop :=
  ∀ {L : Type} (d : Data L) (u : S.E ≃ L) (s : L → A),
    Displays d u S.view → (∀ e, s (u e) = a e) →
      (p d s).Matches (u ∘ f) T.view b

def Exec (p : Pass A B) (a : S.E → A) (enc : X → B) (ε : ℝ)
    (P : (T : State) → Hom S T → (T.E → X) → Prop) : Prop :=
  Build S ε P (fun _ f x => Gives p a f (enc ∘ x))

variable {p : Pass A B} {q : Pass C D} {a : S.E → A} {enc : X → B}
  {ε δ σ : ℝ} {P : (T : State) → Hom S T → (T.E → X) → Prop}

theorem Exec.weaken (h : Exec p a enc ε P) {P' : (T : State) → Hom S T → (T.E → X) → Prop}
    (k : ∀ T f x, P T f x → P' T f x) : Exec p a enc ε P' := by
  obtain ⟨T,f,hf,x,hx,pr⟩ := h
  exact ⟨T,f,hf,x,fun U g => k U _ _ (hx U g),pr⟩

theorem Exec.mono (h : Exec p a enc ε P) (cost : ε ≤ δ) : Exec p a enc δ P := by
  obtain ⟨T,f,hf,x,hx,pr⟩ := h
  exact ⟨T,f,hf.mono cost,x,hx,pr⟩

theorem Exec.read (h : Exec p a enc ε P) (f : C → A) {c : S.E → C}
    (input : ∀ e, f (c e) = a e) : Exec (Pass.read p f) c enc ε P := by
  obtain ⟨T,g,hg,x,hx,pr⟩ := h
  refine ⟨T,g,hg,x,hx,?_⟩
  intro L d u s view ok
  exact pr d u (f ∘ s) view fun e => (congrArg f (ok e)).trans (input e)

theorem Exec.write (h : Exec p a enc ε P) (out : B → C)
    {final : Y → C} (φ : X → Y) (match_out : ∀ x, out (enc x) = final (φ x))
    {Q : (T : State) → Hom S T → (T.E → Y) → Prop}
    (k : ∀ T f x, P T f x → Q T f (φ ∘ x)) :
    Exec (Pass.write p out) a final ε Q := by
  obtain ⟨T,g,hg,x,hx,pr⟩ := h
  refine ⟨T,g,hg,φ ∘ x,fun U i => k _ _ _ (hx U i),?_⟩
  intro L d u s view ok
  obtain ⟨v,seen,m,e⟩ := pr d u s view ok
  exact ⟨v,seen,m,fun y => (congrArg out (e y)).trans (match_out _)⟩

theorem single_ok (f : A → B) (x : S.E → X) (match_out : ∀ e, f (a e) = enc (x e))
    (cost : 0 ≤ ε) (h : ∀ T g, P T g (x ∘ g)) :
    Exec (single f) a enc ε P := by
  refine ⟨S,Hom.id S,(Born.refl _).mono cost,x,h,?_⟩
  intro L d u s view ok
  exact ⟨u,view,fun _ => rfl,fun e => (congrArg f (ok e)).trans (match_out _)⟩

theorem Exec.follow (h : Exec p a enc ε P) (send : A → B → C) (save : B → D → R)
    {mid : Y → D} {final : Z → R} (φ : X → Y → Z)
    (match_out : ∀ x y, save (enc x) (mid y) = final (φ x y)) (cost : ε + δ ≤ σ)
    {Q : (T : State) → Hom S T → (T.E → Z) → Prop}
    (k : ∀ T (f : Hom S T) (x : T.E → X),
      (∀ U (g : Hom T U), P U (f.trans g) (x ∘ g)) →
      Exec q (fun e => send (a (f e)) (enc (x e))) mid δ
       (fun U g y => Q U (f.trans g) (fun e => φ (x (g e)) (y e)))) :
    Exec (Pass.follow p q send save) a final σ Q := by
  obtain ⟨T,f,hf,x,hx,left⟩ := h
  obtain ⟨U,g,hg,y,hy,right⟩ := k T f x hx
  refine ⟨U,f.trans g,(hf.trans hg).mono cost,fun e => φ (x (g e)) (y e),hy,?_⟩
  intro L d u s seen ok
  let t := p d s
  obtain ⟨v,seen',m,e⟩ := left d u s seen ok
  let z := fun b => send (s (t.old b)) (t.value b)
  have hz (b : T.E) : z (v b) = send (a (f b)) (enc (x b)) := by
    have c : t.old (v b) = u (f b) := m b
    exact congrArg₂ send ((congrArg s c).trans (ok _)) (e b)
  obtain ⟨w,shown,n,l⟩ := right t.data v z seen' hz
  have cast (b : U.E) : (q t.data z).old (w b) = v (g b) := n b
  refine ⟨w,shown,?_,?_⟩
  · intro b
    exact (congrArg t.old (cast b)).trans (m _)
  · intro b
    exact (congrArg₂ save ((congrArg t.value (cast b)).trans (e _)) (l b)).trans (match_out _ _)

end Pass
end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.IntegerPad
end
