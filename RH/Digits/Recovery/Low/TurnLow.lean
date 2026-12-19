module
public import RH.Digits.Recovery.Low.TurnReport
public import RH.Digits.Recovery.Low.NumericPulse

/-! The numerical low digit uses the full coordinate of every product.
Only the returned table and the projection to the initial label enter
the computation. An equivalence of label sets is used for the proof. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
open Fan.PulseCode DigitLabels Resonance

variable {E F I : Type} {m n : ℕ}

def RowJob.pull (v : E ≃ F) (t : RowJob F I n) : RowJob E I n :=
  ⟨⟨t.data.labels.change v.symm,t.data.cols.map (Column.pull v)⟩,
    t.order,t.points,t.speed,t.rule,(fun i => t.signal i ∘ v),fun i => t.add i ∘ v⟩

namespace NumericPulse

def columns (x : E → Report m n Pairs) : Table m n E :=
  fun c t l i e => ((if c then (x e).1 else (x e).2).2.2 t l i).2

def low (q b m n k j : ℕ) [NeZero q] :
    RowJob (Fan.PulseCode.output q b m n k).E (Fin n) n :=
  let o := Fan.PulseCode.output q b m n k
  lower b j k o.data o.old (columns o.value)

end NumericPulse
end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
