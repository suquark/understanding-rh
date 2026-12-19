module
public import RH.Prices.Places.Columns.OffsetArithmetic
public import RH.Prices.Places.Profiles.OffsetSchema

/-! Number the masks before enumerating words. A row has one slot
per sensor. Each sensor contributes its head taps followed by side taps.
Lists need only cover their type. Duplicate readings are harmless. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation DigitLabels
open SectorSchema SectorSchema.LinearRow NumberField
namespace ExactPrice.Offset

namespace Enumerate
variable {X Y : Type}

def empty : Labels Empty := ⟨[],fun x => x.elim,inferInstance⟩
def unit : Labels Unit := ⟨[()],by simp,inferInstance⟩

def sum (a : Labels X) (b : Labels Y) : Labels (X ⊕ Y) where
  all := a.all.map Sum.inl ++ b.all.map Sum.inr
  cover
    | .inl x => List.mem_append_left _ (List.mem_map_of_mem (a.cover x))
    | .inr y => List.mem_append_right _ (List.mem_map_of_mem (b.cover y))
  eq := letI := a.eq; letI := b.eq; inferInstance

def sigma {Y : X → Type} (a : Labels X) (b : ∀ x, Labels (Y x)) : Labels (Σ x, Y x) where
  all := a.all.flatMap fun x => (b x).all.map (Sigma.mk x)
  cover x := List.mem_flatMap.mpr ⟨x.1,a.cover x.1,List.mem_map_of_mem ((b x.1).cover x.2)⟩
  eq := by
    letI := a.eq
    letI : ∀ x, DecidableEq (Y x) := fun x => (b x).eq
    infer_instance

def option (a : Labels X) : Labels (Option X) where
  all := none :: a.all.map some
  cover
    | none => List.mem_cons_self ..
    | some x => List.mem_cons_of_mem _ (List.mem_map_of_mem (a.cover x))
  eq := letI := a.eq; inferInstance

def rowLabels {J : Type} (sensor : Labels J) : Labels (RowIndex J) :=
  sum empty (sigma sensor fun _ => unit)

def tapLabels {J : Type} {A B : J → Type} (sensor : Labels J)
    (head : ∀ i, Labels (A i)) (side : ∀ i, Labels (B i)) : Labels (TapIndex A B) :=
  sum empty (sigma sensor fun i => sum (head i) (sigma unit fun _ => side i))

end Enumerate

structure IndexOrder {R L : Type} (S : Sensors R L) where
  sensor : Labels S.I
  head : ∀ i, Labels (S.tent i).I
  side : ∀ i, Labels (S.tent i).J

namespace IndexOrder
open Enumerate
variable {L R : Type} {S T : Sensors R L}

def append (a : IndexOrder S) (b : IndexOrder T) : IndexOrder (S ++ T) where
  sensor := sum a.sensor b.sensor
  head := Sum.rec a.head b.head
  side := Sum.rec a.side b.side

def lower (a : IndexOrder S) (x : S.I → ℝ) : IndexOrder (S.lower x) :=
  ⟨a.sensor,a.head,a.side⟩

variable {S : Sensors (𝓞 ℚ) L}

def rows (a : IndexOrder S) : Labels (Rows S) := rowLabels a.sensor
def taps (a : IndexOrder S) : Labels (Taps S) := tapLabels a.sensor a.head a.side

end IndexOrder
end ExactPrice.Offset
end
