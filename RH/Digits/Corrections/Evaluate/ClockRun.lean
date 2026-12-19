module
public import RH.Digits.Recovery.Splitting.SplitPass
public import RH.Digits.Corrections.Expansion.Estimates
public import RH.Digits.Corrections.Expansion.Run

/-! A clock expression acts on the vector of integer values at a label.
Addition reads the same input twice. Multiplication first changes the
vector by the right factor. Only a block calls the arithmetic split. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Arithmetic
open Fan.IntegerPad Birth NumberField Realization

variable {C L : Type} [DecidableEq C]
abbrev Operand (C L : Type) := (L → ℤ) × (C → ℤ)

def multiply (j : C) (l : L) (a : Operand C L) := a.1 l * a.2 j
def select (i : C) (v : C → ℤ) : C → ℤ := Pi.single i (v i)

def run (split : Program (C → ℤ)) : Expr C L → Pass (Operand C L) (C → ℤ)
  | .diag z keep => Pass.single (fun a i => (if keep i then z else 0) • a.2 i)
  | .block i j l => Pass.write (Pass.read split (multiply j l)) (select i)
  | .add f g => Pass.follow (run split f) (run split g) (fun a _ => a) (· + ·)
  | .mul f g => Pass.follow (run split g) (run split f) (fun a v => (a.1,v)) (fun _ v => v)

def final (split : Program (C → ℤ)) (e : Expr C L) (ends : Finset C) :
    Pass ((L → ℤ) × ℤ) ℤ :=
  Pass.write (Pass.follow (Pass.read split Prod.snd) (run split e)
    (fun a x => (a.1,x)) (fun _ y => y)) (fun y => ∑ c ∈ ends, y c)

variable {K : Type} [Field K] [NumberField K] [IntegralChart K]

def encode (x : C → 𝓞 K) := chartIntegral K ∘ x
def operands {S : State} (ls : L → S.E → 𝓞 K) (x : S.E → C → 𝓞 K)
    (e : S.E) : Operand C L :=
  (fun l => chartIntegral K (ls l e),encode (x e))

def starts {S : State} (ls : L → S.E → 𝓞 K) (x : S.E → 𝓞 K)
    (e : S.E) : (L → ℤ) × ℤ :=
  (fun l => chartIntegral K (ls l e),chartIntegral K (x e))

variable [Fintype C]
def Splitter (p : Params) (hold : (T : State) → C → (T.E → 𝓞 K) → Prop)
    (split : Program (C → ℤ)) : Prop :=
  ∀ (S : State) (x : S.E → 𝓞 K) {h : ℝ}, 0 ≤ h → h ≤ Q p → (∀ i, WidthLE (x i) h) →
    Pass.Exec split (chartIntegral K ∘ x) (encode (C:=C)) (1 / Q p)
      (fun T f xs =>
        (∀ i c, WidthLE (xs i c) (h + overhead p)) ∧
        IsSplit (hold T) (x ∘ f) (Function.swap xs))

def Computes (p : Params) (hold : (T : State) → C → (T.E → 𝓞 K) → Prop)
    (split : Program (C → ℤ)) (η : ℝ) (e : Expr C (Letter p.B)) : Prop :=
  ∀ {h : ℝ}, 0 ≤ h → h + charge p η e ≤ Q p →
    ∀ (S : State) (ls : Letter p.B → S.E → 𝓞 K) (x : S.E → C → 𝓞 K),
    (∀ l i, WidthLE (ls l i) ((p.B : ℝ)^3 + l.cost * η)) →
    (∀ i c, WidthLE (x i c) h) →
    Pass.Exec (run split e) (operands (S:=S) ls x) encode (e.leaves * (1 / Q p))
      (fun T f y => (∀ i c, WidthLE (y i c) (h + charge p η e)) ∧
        Run (hold T) (fun l => ls l ∘ f) e (Function.swap (x ∘ f)) (Function.swap y))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Arithmetic
end
