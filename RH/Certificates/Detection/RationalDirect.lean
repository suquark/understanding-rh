module
public import RH.Prices.Compatibility.HPlus
public import RH.Certificates.Logarithms.IssueStage

/-! Numerical input for the ground price problem. The geometry is a
finite test on rational arrays. The prime part is an integer prefix.
Equality of any two columns is decided without a real coordinate oracle. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
namespace ExactPrice.RationalOnly
open Issue
variable {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K)

def equal (i j : Reading) : Bool :=
  Names.channels (tag i) (tag j) && (raw i).equal (raw j)

theorem equal_iff (i j : Reading) :
    equal i j = true ↔ decode w i = decode w j := by
  rw [equal,Bool.and_eq_true,Names.channels_iff w,tag_ok,tag_ok,
    RationalRead.Name.cell_iff w]
  change _ ∧ RationalRead.seen w (raw i) = RationalRead.seen w (raw j) ↔ _
  rw [data_ok,data_ok,Names.named]

def globalBit : Reading → Bool
  | .inl _ => true
  | .inr _ => false

theorem bit (i : Reading) : Algebraic.globalKey (decode w i) = globalBit i := by
  rcases i with _|⟨_,_,_⟩ <;> rfl

theorem tagging (t : Test Reading) :
    (t.protect globalBit).rename (decode w) =
    (t.rename (decode w)).protect Algebraic.globalKey := by
  simp only [Test.protect,Test.rename,Test.rename_vars]
  congr 1
  induction t.vars with
  | nil => rfl
  | cons x l ih =>
    cases e : globalBit x <;> simp [bit,e,Test.all,Test.rename,ih]
    rfl

end ExactPrice.RationalOnly
end
