module
public import RH.Digits.Recovery.Low.TurnLoop
public import RH.Digits.Recovery.Circuits.Realization
public import RH.Digits.Recovery.Signals.InitialRows

/-! The output keeps the two input lists and the product list of
the last multiplication. The left list was computed in the first stage.
It must be read at the final labels using the accumulated projection. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.PulseCode
open IntegerPad IntegerPad.Pass NumberField Resonance Primes Birth

abbrev Columns (m n : ℕ) (R : Type) :=
  Sector m n R × Sector m n R × Table m n R
abbrev Report (m n : ℕ) (R : Type) := Columns m n R × Columns m n R

variable {m n : ℕ} {R : Type}

def extract (s : Finish m n R) : Report m n R :=
  ((s.1.2.1,s.2.1.2),(s.1.2.2,s.2.2.2))

def plan (b m n k : ℕ) : Pass (Start n Pairs) (Report m n Pairs) :=
  Pass.write (final b m n (k-1)) extract

def output (q b m n k : ℕ) [NeZero q] :
    Output (Resonance.Labels q n) (Report m n Pairs) :=
  plan b m n k (Initial.rows q n b)
    (fun e => (Initial.index e,fun i => Initial.pairZ i e))

variable {K : Type} [Field K] [NumberField K] [IntegralChart K]
    {Q : DigitPrime K} {q : ℕ} {p : Params q} {E : Type}

def branch (a : Branch p n E (Pair K)) (e : E) : Columns p.count n Pairs :=
  (fun i j => chart K (a.x i j e),
   fun i j => chart K (a.y i j e),
   fun ij l j => chart K (a.w ij.1 ij.2 l j e))

def report (a : Fork p n E (Pair K)) (e : E) : Report p.count n Pairs :=
  (branch a.fst e,branch a.snd e)

def coded {p : Params Q.q} (b : ℕ) (r : Realization Q p n) : Prop :=
  Gives (plan b p.count n p.k) (S:=Initial.start p n)
    (fun e => (Initial.ctrl e,fun i => chart K (Initial.input Q i e))) r.f (report r.fork)

theorem project {S T : State} {f : Hom S T} {b m k : ℕ}
    {a : S.E → Start n Pairs} {z : T.E → Finish m n (Pair K)}
    {values : T.E → Report m n Pairs}
    (given : Gives (final b m n (k-1)) a f (finish ∘ z))
    (ok : ∀ e, extract (finish (z e)) = values e) :
    Gives (plan b m n k) a f values := by
  intro L d u x v r
  obtain ⟨w,disp,l,h⟩ := given d u x v r
  exact ⟨w,disp,l,fun e => (congrArg extract (h e)).trans (ok e)⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan.PulseCode
end
