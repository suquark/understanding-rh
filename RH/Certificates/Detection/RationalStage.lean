-- Modified for the v2 source cleanup. See NOTICE.
module
public import RH.Certificates.Detection.RationalDirect

/-! A finite list of rational geometry tests and a finite list of
arithmetic panels specify one joint table. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real

namespace ExactPrice.RationalOnly
open Certified.RationalRead.LocalBound.FiniteDemand
variable {K : Subfield ℂ} [NumberField K]

open Issue Algebraic
variable (w : ℚ ≃+* K) {Z : Kit K}

abbrev RowCode := Test RawCode

def sheet (q : List RowCode) (ps : List Panel) : Test Reading :=
  .both ((Test.all id q).rename global) (series ps)

noncomputable section
open scoped Classical

def Presents (r : RowCode) (t : Test (Obj K Plane)) :=
  ∀ δ p, r.holds δ (p ∘ RationalRead.seen w) ↔ t.holds δ p

def Legal (r : RowCode) := ∃ t : Test (Obj K Plane), Recipe t ∧ Presents w r t

def Spells (q : List RowCode) (s : Finset (Slip Z)) :=
  ∀ δ p, (∀ r ∈ q, Test.holds δ (p ∘ RationalRead.seen w) r) ↔
    ∀ t ∈ s, t.val.holds δ p

omit [NumberField K] in
theorem record (Z : Kit K) (q : List RowCode) (ok : ∀ r ∈ q, Legal w r) :
    ∃ s : Finset (Slip Z), Spells w q s := by
  have sel (r : {r // r ∈ q}) : ∃ t : Slip Z, Presents w r.val t.val := by
    obtain ⟨t,h,g⟩ := ok _ r.prop
    exact ⟨⟨t,h⟩,g⟩
  choose f hf using sel
  refine ⟨(q.attach.map f).toFinset,fun δ p => ?_⟩
  constructor
  · intro h x hx
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    exact (hf y _ _).mp (h _ y.prop)
  · intro h x hx
    exact (hf ⟨x,hx⟩ _ _).mpr (h _ (List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨⟨x,hx⟩,List.mem_attach ..,rfl⟩)))

theorem decode_sheet {q : List RowCode} {s : Finset (Slip Z)}
    (h : Spells w q s) (ps : List Panel) (δ : ℝ) (x : Algebraic.Key K → ℝ) :
    ((sheet q ps).rename (decode w)).holds δ x ↔
      (pages (s,bundleSet w ps)).holds δ x := by
  rw [Test.rename_ok,sheet,Test.holds,Test.rename_ok,Test.all_ok,pages_ok]
  exact and_congr (h δ (x ∘ H)) (all_local w _ x δ)

end

end ExactPrice.RationalOnly
end
