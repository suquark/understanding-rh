module
public import RH.Digits.Recovery.Splitting.SplitSignal
public import RH.Digits.Recovery.Splitting.Tree
public import RH.Digits.Recovery.Splitting.Wall
public import RH.Digits.Recovery.Splitting.Basic
public import RH.Geometry.Width.Cell
public import RH.Digits.Arithmetic.Defs
public import RH.Digits.Labels.Holds
public import RH.Digits.Recovery.Circuits.Defs

/-! A program reads an integer at each label and returns both the
extended labels and the output at each label. The second clause in
Build records agreement at the end of the computation. The first clause
keeps the mathematical guarantees under later label extensions. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.IntegerPad
open DigitLabels ExactSites NumberField Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)

abbrev Program (A : Type) := ∀ {X : Type}, Data X → (X → ℤ) → Output X A

variable {S T : State} {A B : Type}

def Produces (p : Program A) (x : S.E → ℤ) (f : Hom S T) (v : T.E → A) : Prop :=
  ∀ {X : Type} (d : Data X) (u : S.E ≃ X) (sig : X → ℤ),
    Displays d u S.view → (∀ e, sig (u e) = x e) →
      (p d sig).Matches (u ∘ f) T.view v

def Build (S : State) (ε : ℝ)
    (goal : ∀ T : State, Hom S T → (T.E → B) → Prop)
    (now : ∀ T : State, Hom S T → (T.E → B) → Prop) : Prop :=
  ∃ (T : State) (f : Hom S T), Born f ε ∧ ∃ x : T.E → B,
    (∀ U (g : Hom T U), goal U (f.trans g) (x ∘ g)) ∧ now T f x

def fork (a : ℚ) (v : Coord) (s : Finset Coord) : Program (ℤ × ℤ) :=
  fun d y => gate d y a (s ∪ ExactSites.tips a v) (ExactSites.tips a (-v))

variable (K : Type) [Field K] [NumberField K] [IntegralChart K]

def Halves (a : ℚ) (v : Coord) (s : Finset Coord) (x : S.E → 𝓞 K)
    (T : State) (f : Hom S T) (y : T.E → 𝓞 K × 𝓞 K) :=
  Produces (fork a v s) (fun e => chartIntegral K (x e)) f
    (fun e => (chartIntegral K (y e).1,chartIntegral K (y e).2))

def StrongBinary (Q : ℝ) (v : Plane) : Prop :=
  ∀ (S : State) (U : Cell) (sites : Finset Plane), Cell.hull sites = U → ExactSites.Printed sites →
    ∀ (x : S.E → 𝓞 K) {h : ℝ}, 0 ≤ h → h ≤ Q^4 →
    (∀ e, WidthLE (x e) h) → S.center.HoldsOn U x →
    Build S (1 / Q ^ 160) (fun T g (y : T.E → 𝓞 K × 𝓞 K) =>
      (∀ e, (y e).1 + (y e).2 = x (g e)) ∧
      T.center.HoldsOn ↑(U ⊔ wall Q v) (fun e => (y e).1) ∧
      T.center.HoldsOn ↑(U ⊔ wall Q (-v)) (fun e => (y e).2) ∧
      (∀ e, WidthLE (y e).1 (h + 1000 * Real.log Q)) ∧
      ∀ e, WidthLE (y e).2 (h + 1000 * Real.log Q))
      (fun T g y => ∀ (a : ℚ) (u : Coord) (b : Finset Coord), (a:ℝ) = Q →
        point u = v → b.image point = sites → Halves K a u b x T g y)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.IntegerPad
end
