module
public import RH.Digits.Recovery.Signals.CircuitGates
public import RH.Digits.Slot.CircuitScale
public import RH.Digits.Recovery.Signals.InitialRows
public import RH.Digits.Rows.RowJob
/-! For each accepted triple of bins, read one integer from each of
two branches. The first branch uses the inverse controller permutation.
The same calculation works on leading and full coefficients. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
open Resonance DigitLabels Primes

namespace NumericPulse

abbrev Table (m n : ℕ) (E : Type) :=
  Bool → Fan.Bin m × Fan.Bin m → Fan.Bin m → Fin n → E → ℤ

variable {E : Type} {m n : ℕ}

def whole (b k : ℕ) (ctrl : E → Equiv.Perm (Fin n)) (w : Table m n E)
    (i : Fin n) (e : E) : ℤ :=
  ExactSites.packets b k (fun t l => w true t l ((ctrl e).symm i) e) -
    ExactSites.packets b k (fun t l => w false t l i e)

theorem whole_ok {q b : ℕ} {p : Params q} (eB : (b:ℝ) = p.B)
    {R : Type} [CommRing R] (φ : R →+* ℤ)
    (z : Fork p n E R) (ctrl : E → Equiv.Perm (Fin n)) (w : Table p.count n E)
    (hf : ∀ t l i e, w true t l i e = φ (z.fst.w t.1 t.2 l i e))
    (hs : ∀ t l i e, w false t l i e = φ (z.snd.w t.1 t.2 l i e))
    (i : Fin n) (e : E) :
    whole b p.k ctrl w i e = φ (z.raw ctrl p.k i e) := by
  erw [whole, ExactSites.packets_eq eB p.k_ge le_rfl,
    ExactSites.packets_eq eB p.k_ge le_rfl]
  simp only [Fork.raw, Branch.out, Pi.sub_apply, scramble, map_sub,
    Finset.sum_apply,map_sum]
  refine congrArg₂ (· - ·) ?_ ?_
  · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun l _ => hf (a,c) l _ e
  · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun l _ => hs (a,c) l i e

def lower {q : ℕ} (b j k : ℕ) (grid : Data E)
    (a : E → Resonance.Labels q n) (w : Table m n E) : RowJob E (Fin n) n where
  data := grid
  order := DigitOrder.fin n
  points _ := ExactSites.kin b
  speed _ := 10 * k
  rule _ := .scale k
  signal i e := (Initial.pairZ i (a e)).2
  add i e := (q:ℤ)^(j-k) * whole b k (Initial.index ∘ a) w i e

end NumericPulse
end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
