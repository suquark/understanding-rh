module
public import RH.Certificates.Logarithms.IssueStage
public import RH.Certificates.Detection.RationalLimit
public import RH.Certificates.Detection.RationalLegal

/-! One program for every stage. All arithmetic requests and all printed
rational geometry tests are visited, with the same answers in each stage.
No compatibility is imposed on answers at different stages. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter Topology Real
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.RationalOnly
open Certified.RationalRead.LocalBound.FiniteDemand
variable {K : Subfield ℂ} [NumberField K]

open Issue

def fits (w : ℚ ≃+* K) (n : GroundInput) (y : Readings K) :=
  ((sheet (requests n) n.arithmetic).rename (decode w)).holds 0 (Algebraic.columns (response y))

def answers (w : ℚ ≃+* K) : Filter (Unified.Row K) :=
  Filter.bind (atTop : Filter ℕ) fun n =>
    Filter.principal (response '' {y | fits w (prefixAt n) y})

variable (w : ℚ ≃+* K) {Z : Kit K}

theorem above {P : Unified.Row K → Prop} :
    (∀ᶠ u in answers w, P u) ↔
    ∀ᶠ n in atTop, ∀ y, fits w (prefixAt n) y → P (response y) := by
  simp only [answers,eventually_bind,eventually_principal,Set.forall_mem_image,Set.mem_ofPred_eq]

theorem check_row {n : GroundInput} {y} (hy : fits w n y) :
    (∀ t ∈ requests n, t.holds 0 ((response y).H ∘ RationalRead.seen w)) ∧
    ∀ b ∈ bundleSet w n.arithmetic,
      Asked b.1 b.2.1 b.2.2 0 (response y).H ((response y).P b.1) := by
  have h := hy
  unfold fits at h
  rw [Test.rename_ok,sheet,Test.holds,Test.rename_ok,Test.all_ok,all_local] at h
  exact h

theorem trim (q : GroundInput) (n : ℕ) {y} (hy : fits w (q.grow n) y) :
    fits w (prefixAt n) y := by
  unfold fits at *
  simp only [Test.rename_ok,sheet,Test.holds,Test.all_ok,Issue.series,requests,
    GroundInput.grow,List.filterMap_append,List.mem_append] at hy ⊢
  exact ⟨fun x hx => hy.1 x (.inr hx),fun x hx => hy.2 x (.inr hx)⟩

def reader : Price (answers w) where
  w := w
  ask c _ h := by
    apply (above w).mpr
    filter_upwards [eventually_gt_atTop (Encodable.encode c)] with n hn y hy
    exact (check_row w hy).1 _ (includes h hn)

/-- The program visits each primitive request on every sufficiently late page. -/
theorem scanned_one (i : Issue.Input) :
    ∀ᶠ u in answers w, Issue.Paid ((Issue.printOne i).bundle w) u := by
  classical
  apply (above w).mpr
  filter_upwards [eventually_gt_atTop (Encodable.encode i)] with n hn y hy
  exact (check_row w hy).2 _ (List.mem_toFinset.mpr
    (List.mem_map_of_mem (Issue.printed i hn)))

/-- Write the given task once. A target, one wire, and one checked local
rule are the three possible inputs. Finite intersections keep their
statements on the same answer, for all tasks in the supplied family. -/
theorem scanned (s : Finset (Unified.Bundle K)) :
    ∀ᶠ u in answers w, ∀ b ∈ s, Asked b.1 b.2.1 b.2.2 0 u.H (u.P b.1) := by
  classical
  refine (eventually_all_finset s).mpr ?_
  rintro ⟨d,I,E⟩ _
  obtain ⟨j,rfl⟩ := RationalRead.job_full w d
  have wires (e : Unified.Edge) : ∀ᶠ u in answers w,
      -(0:ℝ) ≤ recorded u.H (u.P (j.task w)) (segment K e.val) 1 := by
    let g := (index e.val.1,index e.val.2)
    have same : RationalRead.edge g.1 g.2 = e := Subtype.ext (Prod.ext e.prop.1 e.prop.2)
    filter_upwards [scanned_one w ⟨j,some (.inl g)⟩] with u h
    exact h.2.1 e (List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨g,List.mem_cons_self,same⟩))
  have rule (i : Unified.Item (j.task w)) : ∀ᶠ u in answers w,
      i.t.loss i.v.val.resPrime.val u.H (u.P (j.task w) i.v) ≤ 0 := by
    obtain ⟨a,v,eq⟩ := Issue.completed w j i
    filter_upwards [scanned_one w ⟨j,some (.inr a)⟩] with u h
    have pay := h.2.2 (a.item w)
      (List.mem_toFinset.mpr (List.mem_map_of_mem List.mem_cons_self))
    rwa [v,eq] at pay
  filter_upwards [scanned_one w ⟨j,none⟩,
    (eventually_all_finset E).mpr (fun e _ => wires e),
    (eventually_all_finset I).mpr (fun i _ => rule i)] with u target wire cost
  exact ⟨target.1,wire,cost⟩

end ExactPrice.RationalOnly
end
