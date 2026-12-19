module
public import RH.Prices.Layer.StockExtend
public import RH.Prices.Stock.StockAverage
public import RH.Prices.Stock.StockBeam
public import RH.Prices.Supply.Quick

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open scoped Classical
noncomputable section
namespace FiniteStock
variable {K I J T : Type} [Field K] {A : Rows K I} {B : Rows K J} {C : Rows K T}

open Cube
abbrev Price (K I : Type) [Field K] := Obj K I → ℝ

def label [Finite J] (p : Price K I) (f : J → I) :=
  p (Raw.label K f (Fin 2)).obj

def Pass (w : Cube.Checked.Outline K) (p : Price K w.B) : Prop :=
  (∀ ij ∈ w.window.pairs,
    |distTable p ij.1 ij.2 - dist (w.b ij.1) (w.b ij.2)| ≤ w.window.tol) ∧
  ∀ W ∈ w.window.caps, p W.1 ≤ W.2 + w.window.tol

variable {S : Type}
/-- Finite, normalized tests. The conclusions on an extension refer to
the old tensors on that same extension. -/
structure Good [Finite S] (w : Cube.Checked.Outline K) (γ : ℝ) (T : Obj K S)
    (L : Finset (Obj K S × ℝ)) (d : Device K S w.B) : Prop where
  binary : BinaryProduct d.scaffold.obj (w.C * d.J)
  floor (A : InsertRows.Rows K (w.B ⊕ d.X)) :
    ∀ᶠ p in A.rows, (d.J:ℝ) * p (Obj.map Sum.inl w.pins) ≤ p d.scaffold.obj
  lower (A : InsertRows.Rows K (w.B ⊕ d.X)) : Settled A.rows id →
    (∀ᶠ p in A.rows, Pass w (p ∘ Obj.map Sum.inl)) →
    ∀ᶠ p in A.rows, (d.J:ℝ) * (p (Obj.map Sum.inl w.pins) + γ - 1) ≤
      p d.scaffold.obj + ∑ i, p (d.place i T)
  upper (B : Type) [Fintype B] (f : w.B → B) (A : InsertRows.Rows K B) :
    Settled A.rows id → (∀ᶠ p in A.rows, Pass w (p ∘ Obj.map f)) →
    ∃ Q : InsertRows.Rows K (B ⊕ d.X), Settled Q.rows id ∧ Preserves A.rows Sum.inl Q.rows ∧
      ∀ᶠ p in Q.rows, let q : Price K (w.B ⊕ d.X) := p ∘ Obj.map (Sum.map f id)
        q d.scaffold.obj ≤ (d.J:ℝ) * p (Obj.map (Sum.inl ∘ f) w.pins) ∧
        ∃ e : d.Tile → ℝ, (∑ i, e i) ≤ (d.N:ℝ)*d.J ∧
          ∀ i, ∀ W ∈ L, (d.N:ℝ) * (q (d.place i W.1) + label q (Sum.inr ∘ d.tile i)) ≤ W.2 + e i
end FiniteStock
