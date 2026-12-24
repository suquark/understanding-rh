-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Certificates.Elimination.LogNames
public import RH.Certificates.Unified.UnifiedForms

/-! The global price is shared between requests. Local prices have a
separate coordinate for each target, place and tensor. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open Certified Certified.Watch OneTarget Filter Topology
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Unified
open Setting FiniteRows
variable {K : Subfield ℂ} [NumberField K]

namespace Algebraic

abbrev Key (K : Subfield ℂ) [NumberField K] :=
  Obj K Plane ⊕ Σ d : Task K, ↥d.primes × Obj K Plane

abbrev Sheet (K : Subfield ℂ) [NumberField K] := ExactPrice.Test (Key K)

def H (a : Obj K Plane) : Key K := .inl a
def P (d : Task K) (v : ↥d.primes) (a : Obj K Plane) : Key K := .inr ⟨d,v,a⟩

def columns (r : Row K) : Key K → ℝ
  | .inl a => r.H a
  | .inr ⟨d,v,a⟩ => r.P d v a

def localList (d : Task K) (I : Finset (Item d)) (E : Finset Edge) : Sheet K :=
  .both (ExactPrice.budget d.rate H (P d) Finset.univ.toList d.target d.mass)
    (.both (ExactPrice.Test.all (fun e : Edge =>
      ExactPrice.budget d.rate H (P d) Finset.univ.toList (segment K e.val) 1) E.toList)
     (ExactPrice.Test.all (fun i : Item d =>
        ExactPrice.prime d.rate H (P d i.v) i.v.val.resPrime.val i.t) I.toList))

theorem local_ok (d : Task K) (I : Finset (Item d)) (E : Finset Edge) (δ : ℝ)
    (x : Key K → ℝ) :
    (localList d I E).holds δ x ↔ Asked d I E δ (x ∘ H) (fun v => x ∘ P d v) := by
  simp only [localList,Asked,ExactPrice.Test.holds,ExactPrice.budget_ok,
    ExactPrice.Test.all_ok,ExactPrice.prime_ok,Finset.mem_toList]
  rfl

variable {Z : Kit K}
def pages (r : Form Z) : Sheet K :=
  .both (ExactPrice.Test.all (fun t : Slip Z => t.val.rename H) r.1.toList)
    (ExactPrice.Test.all (fun b : Bundle K =>
      localList b.1 b.2.1 b.2.2) r.2.toList)

theorem pages_ok (r : Form Z) (δ : ℝ) (x : Key K → ℝ) :
    (pages r).holds δ x ↔
      (∀ t ∈ r.1, t.val.holds δ (x ∘ H)) ∧
      ∀ b ∈ r.2, Asked b.1 b.2.1 b.2.2 δ (x ∘ H) (fun v => x ∘ P b.1 v) := by
  simp only [pages,ExactPrice.Test.holds,ExactPrice.Test.all_ok,ExactPrice.Test.rename_ok,
    local_ok,Finset.mem_toList]

def globalKey : Key K → Bool
  | .inl _ => true
  | .inr _ => false

def Exact (r : Form Z) (u : Row K) :=
  (∀ x, 0 ≤ u.h x) ∧
  (∀ t ∈ r.1, t.val.holds 0 u.H) ∧
  ∀ b ∈ r.2, Asked b.1 b.2.1 b.2.2 0 u.H (u.P b.1)

end Algebraic

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.Unified
end
