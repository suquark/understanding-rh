module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.FiniteCuts.Products.TransferCore
public import RH.Bounds.PrimePowers.Gain.Path

/-! A program can start after any previously installed masks.
This allows different uses of a signal to use different sets of cuts. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace Classical
open Set Bose

theorem On.rename {R L X Y : Type} [CommRing R] {T : Bose R L X} {U : Bose R L Y}
    {x : Signal R L X} {G : ℝ} {p i : ℕ} {A : Set Plane} {f : X → Y}
    (h : On T p i G A x) (emb : T.Embeds U f) :
    On U p i G A (Signal.rename f x) := by
  obtain ⟨g,hg,above⟩ := h
  exact ⟨g,emb.tag hg,above⟩

structure Goal (R L X : Type) [CommRing R] where
  holds : ∀ {Y : Type}, Bose R L Y → (X → Y) → Prop
  keep : ∀ {Y Z : Type} {U : Bose R L Y} {V : Bose R L Z} {i : X → Y} {j : Y → Z},
    holds U i → U.Embeds V j → holds V (j ∘ i)

variable {R L X : Type} [CommRing R] {T : Bose R L X} {x y : Signal R L X}
  {p a b : ℕ} {G : ℝ} {A B C D : Set Plane} {P Q : Goal R L X}

def Goal.both (P Q : Goal R L X) : Goal R L X where
  holds U i := P.holds U i ∧ Q.holds U i
  keep h e := ⟨P.keep h.1 e, Q.keep h.2 e⟩

def Can (T : Bose R L X) (P : Goal R L X) :=
  ∀ (Y : Type) (U : Bose R L Y) {i : X → Y}, T.Embeds U i → ∀ {ε : ℝ}, 0 < ε →
    ∃ (Z : Type) (V : Bose R L Z) (j : Y → Z), U.Path V j ε ∧ P.holds V (j ∘ i)

theorem Can.base (h : P.holds T id) : Can T P := by
  intro Y U i hi ε he
  exact ⟨_,U,id,.refl _ he.le,P.keep (i:=id) (j:=i) h hi⟩

theorem Can.run (h : Can T P) {ε : ℝ} (he : 0 < ε) :
    ∃ (Z : Type) (V : Bose R L Z) (j : X → Z), T.Path V j ε ∧ P.holds V j :=
  h X T (.refl _) he

theorem Can.bind (h : Can T P)
    (step : ∀ {Y : Type} {U : Bose R L Y} {i : X → Y},
        T.Embeds U i → P.holds U i → ∀ {ε : ℝ}, 0 < ε →
        ∃ (Z : Type) (V : Bose R L Z) (j : Y → Z), U.Path V j ε ∧ Q.holds V (j ∘ i)) :
    Can T Q := by
  intro Y U i hi ε he
  obtain ⟨Z,V,j,path,ok⟩ := h Y U hi (half_pos he)
  obtain ⟨W,W',k,path',ok'⟩ := step (hi.trans path.embeds) ok (half_pos he)
  exact ⟨_,_,_,(path.trans path').mono (add_halves _).le,ok'⟩

theorem Can.both (h : Can T P) (k : Can T Q) : Can T (P.both Q) := by
  apply h.bind
  intro Y U i hi hp ε he
  obtain ⟨Z,V,j,path,q⟩ := k Y U hi he
  exact ⟨_,_,_,path,P.keep hp path.embeds,q⟩

theorem Can.map (h : Can T P)
    (step : ∀ {Y : Type} {U : Bose R L Y} {i : X → Y}, P.holds U i → Q.holds U i) :
    Can T Q := by
  apply h.bind
  intro Y U i _ hp ε he
  exact ⟨_,_,id,.refl U he.le,step hp⟩

def checkAt (x : Signal R L X) (p a : ℕ) (G : ℝ) (S : Set Plane) : Goal R L X where
  holds V i := On V p a G S (Signal.rename i x)
  keep h e := by
    have v := On.rename h e
    rw [Signal.rename_rename] at v
    exact v

end OAI.NumberTheory.ExtendedRiemannHypothesis.FiniteCuts
end
