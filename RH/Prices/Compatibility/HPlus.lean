-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Bounds.Upper.BillRows
import Mathlib.Tactic.Linarith

/-! Geometric requests come from the five rules in TrialRule.
The table can be read at finite precision without deciding real equality. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real
open scoped Classical
namespace Certified.RationalRead.LocalBound.FiniteDemand
variable {K : Subfield ℂ} [NumberField K] (Z : Kit K)

open Algebraic

abbrev Batch := Unified.Form Z

variable {Z}

abbrev Readings (K : Subfield ℂ) [NumberField K] := Algebraic.Key K → ExactPrice.Amount

def localAmount (w : Readings K) (d : Unified.Task K) (v : ↥d.primes) (a : Obj K Plane) :=
  w (Algebraic.P d v a)

def response (w : Readings K) : Unified.Row K :=
  ⟨fun a => max 0 (w (Algebraic.H a)).val / log 2,
   fun d v a => (localAmount w d v a).val⟩

variable (Z)
/-- Any exact answer in the amount format is accepted. This permits
the solver to merge additional names when their prices are compatible. -/
def plus : Filter (Unified.Row K) :=
  Filter.bind (atTop : Filter (Batch Z)) fun r =>
    Filter.principal (response '' {w | Algebraic.Exact r (response w)})

lemma above_plus {P : Unified.Row K → Prop} :
    (∀ᶠ u in plus Z, P u) ↔
      ∀ᶠ r : Batch Z in atTop, ∀ w, Algebraic.Exact r (response w) → P (response w) := by
  simp only [plus,eventually_bind,eventually_principal,Set.forall_mem_image,Set.mem_ofPred_eq]

lemma plus_le : plus Z ≤ demand Z := by
  intro s hs
  apply (above_plus Z (P:=fun u => u ∈ s)).mpr
  filter_upwards [(above Z (P:=fun u => u ∈ s)).mp hs] with r hr w yes
  exact hr _ yes

variable {Z}
theorem prepared [PrimeBase K] (seed : Z.Seed) (funded : PanelFunded Z) (r : Batch Z)
    {t : Algebraic.Sheet K} (rep : ∀ δ x, t.holds δ x ↔ (pages r).holds δ x)
    (δ : ℝ) (hd : 0 < δ) : ∃ x, (t.protect globalKey).holds δ x := by
  have : (paper Z).NeBot := paper_live Z seed
  have j := eventually_all.mpr fun t : ↥r.1 => t.val.prop.certify Z δ hd
  -- Merge only requests for the same task, including its rate.
  -- The numerical calculation reads each bundle exactly as submitted.
  let tasks := r.2.image Sigma.fst
  let I (d : Unified.Task K) := r.2.biUnion fun b =>
    if h : b.1 = d then h ▸ b.2.1 else ∅
  let E (d : Unified.Task K) := r.2.biUnion fun b =>
    if b.1 = d then b.2.2 else ∅
  have l := eventually_all.mpr fun d : ↥tasks =>
    local_supply Z funded d.val (I d.val) (E d.val) hd
  obtain ⟨p,nn,j',b⟩ := ((paper_nn Z).and (j.and l)).exists
  choose P cert using b
  let u : Unified.Row K := ⟨p,fun d => if h : d ∈ tasks then P ⟨d,h⟩ else 0⟩
  refine ⟨columns u, ExactPrice.Test.allow _ ((rep ..).mpr ((pages_ok ..).mpr
    ⟨fun t h => j' ⟨t,h⟩,?_⟩)) hd.le ?_⟩
  · intro t h
    have ht : t.1 ∈ tasks := Finset.mem_image_of_mem _ h
    change Asked t.1 _ _ _ u.H (u.P t.1)
    simp only [u,dite_eq_left ht]
    obtain ⟨a,e,c⟩ := cert ⟨t.1,ht⟩
    refine ⟨a,fun i hi => e i ?_,fun i hi => c i ?_⟩
    · exact Finset.mem_biUnion.mpr ⟨t,h,by simpa using hi⟩
    · exact Finset.mem_biUnion.mpr ⟨t,h,by simpa using hi⟩
  · rintro (v|i) h
    · exact mul_nonneg (nn v) (log_nonneg (by norm_num))
    · cases h

end Certified.RationalRead.LocalBound.FiniteDemand
end
