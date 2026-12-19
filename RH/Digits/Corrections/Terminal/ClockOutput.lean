module
public import RH.Digits.Corrections.Terminal.ClockAll
public import RH.Digits.Corrections.Expansion.DemandPairJobs
public import RH.Digits.Recovery.Low.TurnLow

/-! For output lane i read the inverse permutation of each product.
Correct the product by summing the integer from each bit position
times the signed place value, then multiply by the integral power
that remains after the low-letter scale has been removed. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Terminal
open Fan.IntegerPad Arithmetic DigitLabels Resonance Primes NumberField Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {X W E : Type} {n B k : ℕ}

open DigitSum

def total {A : Type} (xs : Labels A) (f : A → ℤ) : ℤ :=
  let := xs.eq
  ∑ x ∈ xs.all.toFinset, f x

theorem total_eq {A F : Type} [Fintype F] (xs : Labels A) (u : A ≃ F)
    (f : A → ℤ) (g : F → ℤ) (h : ∀ x, f x = g (u x)) :
    total xs f = ∑ y, g y := by
  let := xs.eq
  let : Fintype A := Fintype.ofEquiv F u.symm
  have all : xs.all.toFinset = Finset.univ := by
    ext v
    exact iff_of_true (List.mem_toFinset.mpr (xs.cover _)) (Finset.mem_univ _)
  rw [total,all]
  exact Fintype.sum_equiv u f g h

def amount (q j r D : ℕ) (a : SeedBank.Sheet X W E n) (d : BitDeck X E n B)
    (i : Fin n) (y : E) (val : W × Fin n × d.Y → ℤ) : ℤ :=
  (q:ℤ)^j * a.total i y - total a.tokens (fun w =>
    let l := (a.perm w y).symm i
    (q:ℤ)^(j-r*D) * total d.bits (fun k => d.weight k * val (w,l,k)))

def job (q m b j r D : ℕ) (a : SeedBank.Sheet X W E n) (d : BitDeck X E n B)
    (e : Tree B k) (g : Data E) :
    RowJob (table q r a d e g).E (X × Fin n × d.Y × Fin B) n where
  data := (table q r a d e g).data
  order := d.order
  points l := a.xGrid l.1
  speed _ := ((m:ℚ)*(b:ℚ)^210)^40
  rule l := .fixed (d.intervals l)
  signal l y :=
    let z := (table q r a d e g).old y
    (q:ℤ)^r * d.bit l.1 l.2.1 l.2.2.1 z + d.pad l z
  add i y := amount q j r D a d i ((table q r a d e g).old y).1 ((table q r a d e g).value y)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Terminal
end
