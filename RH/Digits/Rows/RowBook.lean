module
public import RH.Digits.Recovery.Low.LowPoints
public import RH.Digits.Recovery.Signals.LabelClosing
public import RH.Digits.Comparison.FrameGrid
public import RH.Digits.Addition.Invariant

/-! Input to the digit fold. A column has a rational site and one letter
per member of a finite alphabet. A low row has rational sites, a speed,
one interval rule and an integer signal. The two other integer arrays
record the initial output and the accumulated sum. -/
@[expose] public section
open OAI.NumberTheory.Transcendence.Tensor NumberField
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
open Primes DigitLabels

structure RowBook (E I : Type) (n : ℕ) where
  data : Data E
  order : DigitOrder I
  points : I → Finset ExactSites.Coord
  speed : I → ℚ
  rule : I → LowRule
  signal : I → E → ℤ
  output : Fin n → E → ℤ
  acc : Fin n → E → ℤ

namespace RowBook
variable {E F I J : Type} {n : ℕ}

def step (a : RowBook E I n) (b : RowBook F J n) : RowBook (E × F) (I ⊕ J) n where
  data := a.data.prod b.data
  order := a.order.add b.order
  points := Sum.elim a.points b.points
  speed := Sum.elim a.speed b.speed
  rule := Sum.elim a.rule b.rule
  signal := Sum.elim (fun i p => a.signal i p.1) (fun j p => b.signal j p.2)
  output i p := a.output i p.1
  acc i p := a.acc i p.1 + b.acc i p.2

variable {Q : DigitPrime ℚ} {L : Band} {V : View Plane E} {U : View Plane F}
  {a : I → Low Q E} {b : J → Low Q F} {y w : Fin n → E → 𝓞 ℚ} {o z : Fin n → F → 𝓞 ℚ}

structure Presents (r : RowBook E I n) (L : Band) (V : View Plane E) (a : I → Low Q E)
    (y w : Fin n → E → 𝓞 ℚ) : Prop where
  listed : Shows r.data.cols V
  hull : ∀ i, (a i).cell = Cell.hull ((r.points i).image ExactSites.point)
  height : ∀ i, (r.speed i : ℝ) = (a i).v
  digits : ∀ D : IntervalTable, L.intervals = D.image (fun p => ((p.1:ℝ),(p.2:ℝ))) →
    ∀ i, (a i).S.intervals = (LowRule.read D (r.rule i)).image (fun p => ((p.1:ℝ),(p.2:ℝ)))
  low : ∀ i e, r.signal i e = Rat.integerIndex ((a i).x e)
  high : ∀ i e, r.output i e = Rat.integerIndex (y i e)
  val : ∀ i e, r.acc i e = Rat.integerIndex (w i e)

namespace Presents
variable {r : RowBook E I n} {s : RowBook F J n} (h : r.Presents L V a y w)

def lows (h : r.Presents L V a y w) : LowPoints L a :=
  ⟨r.order,r.points,r.speed,h.hull,h.height,r.rule,h.digits⟩

theorem append (h : r.Presents L V a y w) (k : s.Presents L U b o z) :
    (r.step s).Presents L (V.prod U)
      (Sum.elim (fun i => (a i).comap Prod.fst) (fun j => (b j).comap Prod.snd))
      (fun i => y i ∘ Prod.fst) (fun i e => w i e.1 + z i e.2) := by
  let t := h.lows.pair k.lows
  refine ⟨(h.listed.pull Prod.fst).join (k.listed.pull Prod.snd),t.hull,t.height,
    t.digits_ok,?_,fun i e => h.high i e.1,?_⟩
  · rintro (i|j) e
    · exact h.low i e.1
    · exact k.low j e.2
  · intro i e
    change r.acc i e.1 + s.acc i e.2 = _
    rw [h.val,k.val,map_add]

end Presents
end RowBook
end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
