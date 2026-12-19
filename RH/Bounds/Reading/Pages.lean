module
public import RH.Prices.Derivation.Joint
public import RH.Prices.Rules.TensorHeight
public import RH.Prices.Rules.Reveal
public import RH.Tensor.Wires.Basic
public import RH.Tensor.Wires.Powers
public import RH.Prices.Program.BitLedger
public import RH.Prices.Height.Spec
public import RH.Prices.Joint.Relay

/-! Choose the tensor power from the support, places and precision before
evaluating any price. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open Certified (Kit)
open scoped Classical

/-- On the original layout only occupied sites matter. -/
def returnTo {S : Finset Plane} (y : S) (x : Plane) : S :=
  if h : x ∈ S then ⟨x,h⟩ else y

structure Desk (K : Subfield ℂ) [NumberField K] where
  X : Type
  [fin : Finite X]
  L : Layout Plane X
  z : X → ℤ
  live : (fun x => (z x : K)) ≠ 0
  S : Finset Plane
  y : S
  cover : L.supp ⊆ S
  M : ℕ
  box : ∑ i : S, ‖i.val‖ ≤ (M:ℝ)
  s : Finset (FinPlace K)

attribute [instance] Desk.fin

namespace Desk
variable {K : Subfield ℂ} [NumberField K] (x : Desk K)

def T (i : x.X) : K := x.z i

theorem integer (i : x.X) : x.T i = x.z i := rfl

/-- Put the input tensor on the chosen finite support. -/
def current : Obj K x.S := (Raw.of (x.L.map (returnTo x.y)) x.T).obj

lemma fixed {X : Type} {L : Layout Plane X} (h : L.supp ⊆ x.S) :
    (L.map (returnTo x.y)).map Subtype.val = L := by
  rw [←Layout.map_comp]
  refine (L.map_congr (g:=id) (fun i hi => ?_)).trans L.map_id
  simp [returnTo,show i ∈ x.S from h hi]

end Desk

/-- The precision and the minimum number of copies required for the
finite comparison are independent inputs to the height bound. -/
structure Leaf (K : Subfield ℂ) [NumberField K] extends Desk K where
  J : ℕ
  positive : 0 < J
  minimum : ℕ

namespace Leaf
variable {K : Subfield ℂ} [NumberField K] (x : Leaf K)

/-- Each finite place uses at most the bit budget of the entire table. -/
def bitsPerEntry := Nat.clog 4 (Charges.mass x.z) + 1

def power := max (HeightCount.threshold x.M x.bitsPerEntry x.J
    (x.s.card + 1) x.J) x.minimum + 1

def limit := Certified.FiniteInput.archBits (Charges.mass x.z) x.power + x.power / x.J

lemma limit_le : x.limit ≤ x.power * x.bitsPerEntry := by
  let m := Charges.mass x.z
  have up : m ^ x.power ≤ 4 ^ (x.power * Nat.clog 4 m) := by
    rw [mul_comm,pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) m) _
  rw [bitsPerEntry,mul_add,mul_one]
  exact Nat.add_le_add ((Nat.log_le_clog _ _).trans (Nat.clog_le_of_le_pow up)) (Nat.div_le_self _ _)

end Leaf
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows
end
