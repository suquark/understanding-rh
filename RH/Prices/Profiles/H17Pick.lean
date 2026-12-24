-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Prices.Program.H17Demand
public import RH.Prices.Places.Family.P13Rates
public import RH.Bounds.Reading.Pages

@[expose] public section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth

/-- Codes start at zero. The last possible code is ⌊L*Q/2⌋ + 1. -/
def priceIndices (L Q : ℕ) := Finset.range (L*Q/2 + 2)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth
end

@[expose] public noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open Certified Filter Setting
open scoped Classical

variable {K : Subfield ℂ} [NumberField K]

namespace Depth
/-- For a nonzero table with d entries, coinBits is the least b with d ≤ 2^b. -/
def widths (x : Desk K) (i : Obj K x.S) := x.M * coinBits i

end Depth

namespace Desk

variable (d : Desk K)

def project := Obj.map (K:=K) (returnTo d.y)
def target := ticket d.L (fun x => (d.z x:K))

/-- Only the integer index is free. Each local order, prime and
denominator is already known when we specify the column. -/
structure PageData (Z : Kit K) where
  p : Obj K Plane → ℝ
  F : Finset (Obj K d.S)
  ops : Finset (Depth.Instruction Z d.S)
  Q : ℕ
  code : d.s → Obj K d.S → ℕ
  bounded : ∀ v, ∀ i ∈ F, code v i ∈ Depth.priceIndices (Depth.widths d i) Q
  valid : ∀ v, Depth.Valid Z v.val F ops p (Depth.quoteAt v.val (1/(Q:ℝ)) (code v)) (1/(Q:ℝ))
  balance : -(1/(Q:ℝ) + (Fintype.card ↥d.s:ℝ)*(3*(1/(Q:ℝ)))) ≤
    recorded (fun i => p i * Real.log 2)
      (fun v => Depth.quoteAt v.val (1/(Q:ℝ)) (code v) ∘ d.project) d.target (Charges.mass d.z)

def PageData.h {d : Desk K} {Z : Kit K} (a : d.PageData Z) := 1/(a.Q:ℝ)

end Desk

/-- One finite assignment supplies all prime readings for the prescribed columns. -/
def PanelFunded (Z : Kit K) : Prop :=
  ∀ (x : Desk K) (F : Finset (Obj K x.S)) (ops : Finset (Depth.Instruction Z x.S)),
    (∀ i ∈ F, i ≠ 0) → x.current ∈ F →
    ∀ Q : ℕ, 0 < Q → ∀ᶠ p in Watch.paper Z, ∃ a : x.PageData Z,
      a.p = x.inUnits p ∧ a.Q = Q ∧ a.F = F ∧ a.ops = ops

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows
end
