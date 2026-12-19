module
public import RH.Digits.Corrections.Expansion.TurnBits

/-! Use the first occurrences of the key list, then enumerate lane,
signed binary place and interval in that order. The rows of the
new column table are all functions from those slots to residues. -/
@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open DigitLabels Resonance

def DigitLabels.Labels.distinct {X : Type} (a : DigitLabels.Labels X) : DigitOrder X :=
  letI := a.eq
  let t := a.all.reverse.dedup.reverse
  have hit (x : X) : x ∈ t := by simp [t,a.cover x]
  have uniq : t.Nodup := by simp [t,List.nodup_dedup]
  ⟨t.length,⟨t.get,(fun x => Column.index t x (hit x)),
    (fun i => uniq.get_inj_iff.mp (Column.at_index _ _ _)),
    fun x => Column.at_index _ _ _⟩⟩

namespace Clock.BitDeck
open Bits
variable {X W E : Type} {n : ℕ}

def make (q m B u : ℕ) [NeZero q] (rep : ZMod q → ℤ) (a : SeedBank.Sheet X W E n) :
    BitDeck X E n B :=
  let order := maskOrder a.keys.distinct n B
  { Y := Places B
    Fresh := (X × Fin n × Places B × Fin B) → ZMod q
    data := outputs order (DigitLabels.Labels.modular q) (fun i => a.xGrid i.1)
    bits := (DigitOrder.optional (2*B)).names
    order := order
    weight := Bits.weight
    intervals i := Bits.intervals q m B u i.2.2.2
    bit x l y e := readInteger B y (a.x x l e.1)
    pad i e := rep (e.2 i) }

end Clock.BitDeck
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
