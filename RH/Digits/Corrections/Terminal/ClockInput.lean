module
public import RH.Digits.Corrections.Terminal.ClockBatch
public import RH.Digits.Corrections.Expansion.TurnBits
public import RH.Digits.Recovery.High.TurnProduce
public import RH.Digits.Recovery.Signals.LabelOps

/-! Integer signals for a full correction table. The two input lists
are independent. One comes from the bank of products. The other lists
the residues attached to bit positions. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Terminal
open Fan.IntegerPad Arithmetic DigitLabels Resonance Primes NumberField Birth
open OAI.NumberTheory.Transcendence.Tensor (Plane)
variable {X W E : Type} {n B k : ℕ}

def axes (a : SeedBank.Sheet X W E n) (w : W) : Angles :=
  ⟨a.rightQ (a.key w),a.yLoQ w,a.wLoQ w,a.wHiQ w⟩

def initial (q r : ℕ) (a : SeedBank.Sheet X W E n) (d : BitDeck X E n B)
    (z : E × d.Fresh) (i : W × Fin n × d.Y) : (Letter B → ℤ) × ℤ :=
  let w := i.1
  let j := i.2.1
  let y := i.2.2
  let x := a.key w
  let b := d.bit x j y z
  let pad := fun l => d.pad (x,j,y,l) z
  (fun
    | .bit => b
    | .low l => (q:ℤ)^r * b + pad l
    | .pad l => pad l,
   a.y w j z.1)

def table (q r : ℕ) (a : SeedBank.Sheet X W E n) (d : BitDeck X E n B)
    (e : Tree B k) (g : Data E) : Output (E × d.Fresh) ((W × Fin n × d.Y) → ℤ) :=
  ensemble q n a.tokens d.bits (axes a) e (g.prod d.data) (initial q r a d)

theorem parallel {A F G : Type} (g : Data E) (d : Data F) {V : View Plane A}
    {U : View Plane G} {u : A ≃ E} {v : G ≃ F}
    (hg : Displays g u V) (hd : Displays d v U) :
    Displays (g.prod d) (u.prodCongr v) (V.prod U) := by
  have both := (hg.pull (Prod.fst : A × G → A)).join (hd.pull Prod.snd)
  simp only [Displays,Data.prod,List.map_append,List.map_map] at ⊢
  simp only [List.map_map] at both
  exact both

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Terminal
end
