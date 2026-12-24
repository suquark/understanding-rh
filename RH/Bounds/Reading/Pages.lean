-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Prices.Derivation.Global
public import RH.Prices.Rules.Basic
public import RH.Prices.Rules.Soft
public import RH.Tensor.Wires.Basic
public import RH.Prices.Program.BitLedger
public import RH.Prices.Height.Spec
public import RH.Prices.Joint.Relay

/-! Choose the tensor power from the support, places and precision before
evaluating any price. -/

@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth

/-- Use the least integer that bounds both 1 and 1/rate. It multiplies
the radius and the depth denominator without changing any site. -/
def factorQ (rate : ℚ) : ℕ := max 1 ⌈1 / rate⌉₊

lemma one_le_factorQ (rate : ℚ) : 1 ≤ factorQ rate := le_max_left _ _

lemma inv_le_factorQ (rate : ℚ) : 1 / rate ≤ (factorQ rate : ℚ) :=
  (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth
end

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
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
  rate : ℚ
  rate_pos : 0 < rate
  scaled_box : ∑ i : S, ‖i.val‖ ≤ (rate : ℝ) * M

attribute [instance] Desk.fin

namespace Desk
variable {K : Subfield ℂ} [NumberField K] (x : Desk K)

def inUnits (p : Obj K Plane → ℝ) (i : Obj K Plane) := p i / (x.rate : ℝ)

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

/-- Moving the base of the exponents by this many bits absorbs both
rounding the local norms and quoting all labels on one path together. -/
def reserve := 4 * Depth.factorQ x.rate

def power := max ((x.reserve + 3)*(x.s.card + 1)*x.J) x.minimum + 1

def limit := Certified.FiniteInput.archBits (Charges.mass x.z) x.power + x.power / x.J

lemma space : (x.reserve + 3)*(x.s.card + 1) ≤ x.power / x.J :=
  (Nat.le_div_iff_mul_le x.positive).mpr (Nat.le_succ_of_le (le_max_left _ _))

lemma budget_pos : x.J ≤ x.power :=
  (Nat.le_mul_of_pos_left x.J (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))).trans
    (Nat.le_succ_of_le (le_max_left _ _))

lemma margin : 4 ≤ (x.rate:ℝ)*x.reserve := by
  have h := (div_le_iff₀ x.rate_pos).mp (Depth.inv_le_factorQ x.rate)
  have le : 1 ≤ x.rate * (Depth.factorQ x.rate:ℚ) := by rwa [mul_comm]
  have e : 4 ≤ x.rate * (x.reserve:ℚ) := by
    rw [reserve,Nat.cast_mul,Nat.cast_ofNat]
    linarith
  exact_mod_cast e

end Leaf
end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows
end
