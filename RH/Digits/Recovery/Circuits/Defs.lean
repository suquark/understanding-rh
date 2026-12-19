module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Digits.Recovery.Signals.LabelFresh
public import RH.Digits.Recovery.Splitting.CopyFlow
public import RH.Digits.Recovery.Splitting.Pad
public import RH.Digits.Labels.Holds
public import RH.Geometry.Width.Cell

public import RH.Digits.Labels.Read

/-!
# Birth errors

We formalize t:birth for use in constructing the clock and pulse.
Contexts with all-classical legs, a finite nonempty label set, and
a full label at the center are packaged as `State`s.

An extension records the projection back to the old labels. The two
read comparisons are now proved directly by induction on this record.

`Can S ε P` describes what we can build on top of state `S` by
a sequence of births with total error at most ε. It is like a
specification in a program logic. For example to split an integer signal
`x`, we may aim for

    Can S ε fun T f y => y + (...) = x ∘ f ∧ ...

asking that, in the end, we get a signal `y` with a certain property
in our final state. Intermediate specifications compose by
`Can.bind`, since they are guaranteed in every later extension.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Birth

open OAI.NumberTheory.Transcendence.Tensor

/-- A centered label tensor, as a finite nonempty label space with a
`View`. We always read prices and preservation after centering. -/
structure State where
  /-- Labels. -/
  E : Type
  [finite : Finite E]
  [nonempty : Nonempty E]
  /-- View (to be centered). -/
  view : View Plane E

attribute [instance] State.finite State.nonempty

/-- Centered view: the leg(s) at the origin include the full label. -/
noncomputable abbrev State.center (S : State) := S.view.center

/-- An extension of states: pulls back constants of the local classical
indices to constants of the new local classical indices. -/
structure Hom (S T : State) where
  /-- Projection of labels. -/
  proj : T.E → S.E
  /-- Old local information is available. -/
  map : S.center.comap proj ≤ T.center

variable {S T U V : State}

instance : CoeFun (Hom S T) (fun _ => T.E → S.E) := ⟨Hom.proj⟩

/-- Identity map. -/
def Hom.id (S : State) : Hom S S :=
  ⟨fun x => x, fun _ _ _ h => h⟩

/-- Composition of extensions, in diagram order. -/
def Hom.trans (f : Hom S T) (g : Hom T U) : Hom S U :=
  ⟨f ∘ g, fun _ _ _ h => f.map (g.map h)⟩

open NumberField

/-- The extension must remember which point in the old state each new point projects to. -/
inductive CutsAt : (S T : State) → (T.E → S.E) → ℝ → Prop
  | stable (S : State) : CutsAt S S id 0
  | weaken {S T : State} {f : T.E → S.E} {e d : ℝ} :
      CutsAt S T f e → e ≤ d → CutsAt S T f d
  | concat {S T U : State} {f : T.E → S.E} {g : U.E → T.E} {e d : ℝ} :
      CutsAt S T f e → CutsAt T U g d → CutsAt S U (f ∘ g) (e + d)
  | split {K : Type} [Field K] {Q h : ℝ} (P : Fan.Pad K Q h) (S : State)
      (x : S.E → 𝓞 K) (A B : Finset Plane) (q : 10000 ≤ Q) (U : Cell)
      (hu : U ≤ Cell.hull A) (hx : S.center.HoldsOn U x)
      (fit : ∀ e g, x e - P.rep g ∈ P.box)
      (cost : (U ⊔ Cell.hull B).width - U.width ≤ 8 * Q ^ 210)
      (defect : (Cell.hull A).width + (U ⊔ Cell.hull B).width - U.width -
        (Cell.hull (A ∪ B)).width ≤ 18 / Q ^ 190) :
      CutsAt S (State.mk (S.E × P.G) (S.view.comap Prod.fst ⊔
        (View.copies A Prod.snd ⊔ View.copies B (fun z => x z.1 - P.rep z.2)))) Prod.fst (1/Q^160)

open Fan.IntegerPad

/-- For each numerical starting table, a finite list of splits produces
the new table and keeps its projection to every initial coordinate. -/
def Replay (f : Hom S T) : Prop :=
  ∀ {X : Type} (s : Frame X) (g : S.E → X), s.Presents g S.view →
    ∃ steps : List Instruction, (s.run steps).Presents (g ∘ f) T.view

structure Born (f : Hom S T) (ε : ℝ) : Prop where
  path : CutsAt S T f ε
  replay : Replay f

theorem Born.onGrid {f : Hom S T} {ε : ℝ} (h : Born f ε)
    (input : DigitLabels.Printed S.view) : DigitLabels.Printed T.view := by
  obtain ⟨d,w⟩ := input
  obtain ⟨_,ok⟩ := h.replay (Frame.start d) id (Frame.initial w)
  exact Frame.visible ok

end OAI.NumberTheory.ExtendedRiemannHypothesis.Birth
