module
public import RH.Bounds.Estimates.RateTotal
public import RH.Bounds.Stage.StagePlan
public import RH.Bounds.Stage.StageHigh

/-! Only the ordered names, slopes, integer entries and rational height
data cross this interface. An input has no real coordinate or test. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Activation DigitLabels Graded
open NumberField Certified SectorSchema SectorSchema.LinearRow ExactPrice.Temperatures
namespace ExactPrice.Temperatures
open ExactPrice.Offset

variable {L : Type} {T : Sensors (𝓞 ℚ) L}
    (a : Roster T)

def headOrder (i : T.I) : BranchOrder (T.tent i) := ⟨a.order.head i,a.order.side i⟩

end ExactPrice.Temperatures
namespace ExactPrice.FiniteSlopes
open Offset Offset.Enumerate Pullback

structure Branch where
  A : Type
  B : Type
  heads : Labels A
  sides : Labels B
  head : A → ℚ
  row : ℚ
  side : B → ℚ
  height : Height

structure Sheet (L : Type) where
  J : Type
  order : Labels J
  arm : J → Branch
  coefficient : J → L → ℤ

variable {L : Type}

def armOf {t : Tent} (s : Slopes t) (order : BranchOrder t) (height : Height) : Branch :=
  ⟨t.I,t.J,order.heads,order.sides,s.head,s.row,s.side,height⟩

def project {T : Sensors (𝓞 ℚ) L} (marks : Roster T)
    (H : T.I → Height) : Sheet L where
  J := T.I
  order := marks.order.sensor
  arm j := armOf (marks.slopes j) (headOrder marks j) (H j)
  coefficient i e := (T.z i e).val.num

def Branch.rise (a : Branch) := (a.heads.all.map a.head).headD 0

def adjust {J : Type} (ids : Labels J) (a : J → Branch) (k : ℕ) (extra : Bool) :=
  letI := ids.eq
  multiply (-1) (addAll ids.all.dedup fun i =>
    payment (a i).height k ((a i).rise - (a i).row) ((a i).rise - 1/100) extra)

namespace Sheet
variable (C : Sheet L)

abbrev Rows := RowIndex C.J
abbrev Taps := TapIndex (fun i => (C.arm i).A) (fun i => (C.arm i).B)

def raw (D : Data L) : SectorSchema.Raw L C.Rows C.Taps :=
  tableOf D C.order (fun i => (C.arm i).heads) (fun i => (C.arm i).sides)
    C.coefficient (fun i => (C.arm i).row) (fun i => (C.arm i).head) (fun i => (C.arm i).side)

def shifts : Intercepts C.Rows C.Taps := fun k d => fun
  | none => adjust C.order C.arm k false d
  | some (.inl (.inl e)) => Empty.elim e
  | some (.inl (.inr ⟨i,_⟩)) => (C.arm i).height.loss k d
  | some (.inr (.inl e)) => Empty.elim e
  | some (.inr (.inr ⟨i,_⟩)) => (C.arm i).height.loss k d

end Sheet
end ExactPrice.FiniteSlopes
end
