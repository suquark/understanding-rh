-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Bounds.Replay.PeakBook
public import RH.Certificates.Tables.PageRule
public import RH.Certificates.Elimination.LogLift
public import RH.Certificates.Unified.UnifiedForms
public import RH.Certificates.Unified.LogPages
public import RH.Certificates.Tables.ReadCore
public import RH.Certificates.Tables.SparsePrime

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real
open Envelope.Unified.Ceiling
namespace Certified.RationalRead.LocalBound
variable {K : Subfield ℂ} (w : ℚ ≃+* K)

open scoped Classical
variable [NumberField K]
namespace FiniteDemand

/-- A property holds above a finite demand when one fixed finite collection
of premises guarantees it for every exact answer to every larger request.
No task or prime is sampled in this definition. -/
noncomputable def demand (Z : Kit K) : Filter (Unified.Row K) :=
  Filter.bind (atTop : Filter (Unified.Form Z))
    (fun r => Filter.principal {u | Algebraic.Exact r u})

variable (Z : Kit K)

lemma above {P : Unified.Row K → Prop} :
    (∀ᶠ u in demand Z, P u) ↔
      (∀ᶠ r : Unified.Form Z in atTop, ∀ u, Algebraic.Exact r u → P u) := by
  simp only [demand,eventually_bind,eventually_principal,Set.mem_ofPred_eq]

theorem asked (d : Unified.Task K) (I : Finset (Unified.Item d)) (E : Finset Unified.Edge) :
    ∀ᶠ u in demand Z, Asked d I E 0 u.H (u.P d) := by
  let b : Unified.Bundle K := ⟨d,I,E⟩
  apply (above Z).mpr
  filter_upwards [eventually_ge_atTop ((∅,{b}) : Unified.Form Z)] with r hr u ok
  exact ok.2.2 b (hr.2 (Finset.mem_singleton_self _))

variable (d : Unified.Task K) (v : ↥d.primes)

lemma hot {t} (h : CertifiedOn v.val t) (visible : hits t) :
    ∀ᶠ u in demand Z, t.loss v.val.resPrime.val (d.hat u.H) (u.P d v) ≤ 0 := by
  obtain ⟨B,r,a⟩ := h
  let i : Unified.Item d := ⟨v,B,r,t,a,visible⟩
  filter_upwards [asked Z d {i} ∅] with u ok
  exact ok.2.2 i (Finset.mem_singleton_self _)

end FiniteDemand

end Certified.RationalRead.LocalBound
end
