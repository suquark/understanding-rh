module
public import RH.Digits.Rows.RowReady

/-! At a digit step the old alphabet supplies the fixed output. Only
the new signals and the addition to the accumulator are required. -/
@[expose] public section
open OAI.NumberTheory.Transcendence.Tensor NumberField
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
open Primes DigitLabels

structure RowJob (E I : Type) (n : ℕ) where
  data : Data E
  order : DigitOrder I
  points : I → Finset ExactSites.Coord
  speed : I → ℚ
  rule : I → LowRule
  signal : I → E → ℤ
  add : Fin n → E → ℤ

namespace RowJob
variable {E I F J : Type} {n : ℕ} (b : RowJob F J n)

def asBook : RowBook F J n :=
  ⟨b.data,b.order,b.points,b.speed,b.rule,b.signal,b.add,b.add⟩

def attach (a : RowBook E I n) : RowBook (E × F) (I ⊕ J) n := a.step b.asBook

variable {Q : DigitPrime ℚ} {L : Band} {V : View Plane E} {U : View Plane F}
    {a : RowBook E I n} {low : I → Low Q E} {fresh : J → Low Q F}
    {y w : Fin n → E → 𝓞 ℚ} {z : Fin n → F → 𝓞 ℚ}

abbrev Matches (L : Band) (U : View Plane F) (fresh : J → Low Q F)
    (z : Fin n → F → 𝓞 ℚ) : Prop :=
  b.asBook.Presents L U fresh z z

theorem attach_ok (h : a.Presents L V low y w) (u : b.Matches L U fresh z) :
    (b.attach a).Presents L (V.prod U)
      (Sum.elim (fun i => (low i).comap Prod.fst) (fun j => (fresh j).comap Prod.snd))
      (fun i => y i ∘ Prod.fst) (fun i e => w i e.1 + z i e.2) := h.append u

end RowJob
end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
