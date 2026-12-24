-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Certificates.Tables.ReadCore
public import RH.Certificates.Tables.PageWire
public import RH.Certificates.Enumeration.SplitChannel

/-! A local request carries its target and the checked rules and wires,
in the order in which they were supplied. The prices are variables. -/
@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Certified.RationalRead
open ExactPrice
namespace ExactPrice.Issue
variable {K : Subfield ℂ} [NumberField K] (w : ℚ ≃+* K)

abbrev Reading := RawCode ⊕ Σ j : RationalRead.Job, ↥j.primes × RawCode

def global (c : RawCode) : Reading := .inl c
def atPrime (j : RationalRead.Job) (p : ↥j.primes) (c : RawCode) : Reading := .inr ⟨j,p,c⟩

def raw : Reading → RawCode
  | .inl c => c
  | .inr ⟨_,_,c⟩ => c

def tag : Reading → Names.Channel
  | .inl _ => none
  | .inr ⟨j,p,_⟩ => some (j.primes,j.cell,l1Mass j.cell,j.rate,p.val)

structure Panel where
  target : RationalRead.Job
  localRules : List (RationalRead.Query target)
  wires : List (Grid × Grid)

def Panel.test (b : Panel) : ExactPrice.Test Reading :=
  let j := b.target
  .both (budget j.rate global (atPrime j) j.order j.cell (l1Mass j.cell))
    (.both (.all (fun e : Grid × Grid =>
       budget j.rate global (atPrime j) j.order (gridWire e.1 e.2) 1) b.wires)
      (.all (fun q => ExactPrice.prime j.rate global (atPrime j q.v) q.v.val.val q.test) b.localRules))

noncomputable section
open scoped Classical
def decode : Reading → Algebraic.Key K
  | .inl c => Algebraic.H (RationalRead.seen w c)
  | .inr ⟨j,p,c⟩ => Algebraic.P (j.task w) (j.lift w p) (RationalRead.seen w c)

theorem tag_ok (x : Reading) : Names.address w (tag x) = Names.addr (decode w x) := by
  rcases x with c|⟨j,p,c⟩
  · rfl
  change some (j.primes,j.cell.obj w,l1Mass j.cell,j.rate,p.val) =
    some ((j.primes.image (placeOf w)).image FinPlace.resPrime,j.cell.obj w,l1Mass j.cell,j.rate,p.val)
  rw [Finset.image_image,show FinPlace.resPrime ∘ placeOf w = id from rfl,Finset.image_id]

theorem data_ok (x : Reading) : RationalRead.seen w (raw x) = Names.objOf (decode w x) := by
  rcases x with c|⟨j,p,c⟩ <;> rfl

def Panel.bundle (b : Panel) : Unified.Bundle K :=
  ⟨b.target.task w,(b.localRules.map (RationalRead.Query.item w)).toFinset,
    (b.wires.map fun e => RationalRead.edge e.1 e.2).toFinset⟩

theorem charges (j : RationalRead.Job) (c : RawCode) (m : ℕ)
    (x : Algebraic.Key K → ℝ) (δ : ℝ) :
    (budget j.rate global (atPrime j) j.order c m).holds δ (x ∘ decode w) ↔
    -δ ≤ recorded ((j.task w).hat (x ∘ Algebraic.H)) (fun v => x ∘ Algebraic.P (j.task w) v)
      (RationalRead.seen w c) m := by
  let f (v : ↥(j.task w).primes) :=
    x (Algebraic.P (j.task w) v (RationalRead.seen w c)) -
      x (Algebraic.H (RationalRead.seen w c)) / (j.rate:ℝ)
  simp only [budget,ExactPrice.Test.le_ok,Lin.eval_zero,globalAt_eval,Lin.eval,total_ok,Lin.eval_minus,
    Lin.eval_log,recorded,Task.hat,Function.comp_apply,zero_sub]
  have h := order_sum w j f
  unfold f at h
  simp only [atPrime,global,decode,show (j.task w).rate = j.rate from rfl]
  rw [h]
  exact neg_le

theorem local_ok (j : RationalRead.Job) (q : RationalRead.Query j)
    (x : Algebraic.Key K → ℝ) (δ : ℝ) :
    (ExactPrice.prime j.rate global (atPrime j q.v) q.v.val.val q.test).holds δ (x ∘ decode w) ↔
      (q.item w).t.loss (q.item w).v.val.resPrime.val ((j.task w).hat (x ∘ Algebraic.H))
        (x ∘ Algebraic.P (j.task w) (q.item w).v) ≤ δ := by
  rw [prime_ok]
  change _ ↔ (q.test.map (RationalRead.seen w)).loss q.v.val.val ((j.task w).hat (x ∘ Algebraic.H))
      (x ∘ Algebraic.P (j.task w) (j.lift w q.v)) ≤ δ
  cases q.test <;> rfl

theorem mapped {A B : Type*} [DecidableEq B] (l : List A) (f : A → B) (P : B → Prop) :
    (∀ j ∈ (l.map f).toFinset, P j) ↔ ∀ i ∈ l, P (f i) := by
  constructor
  · exact fun h i hi => h _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨i,hi,rfl⟩))
  · intro h j hj
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hj)
    exact h i hi

theorem Panel.sound (b : Panel) (x : Algebraic.Key K → ℝ) (δ : ℝ) :
    b.test.holds δ (x ∘ decode w) ↔
    Asked (b.bundle w).1 (b.bundle w).2.1 (b.bundle w).2.2 δ
      (x ∘ Algebraic.H) (fun v => x ∘ Algebraic.P (b.bundle w).1 v) := by
  simp only [test,ExactPrice.Test.holds,ExactPrice.Test.all_ok,charges,local_ok,
    Asked,bundle,mapped]
  simp only [RationalRead.seen,gridWire_eq,RationalRead.edge]
  exact and_congr Iff.rfl (and_congr Iff.rfl
    (mapped b.localRules (RationalRead.Query.item w) (fun i =>
      i.t.loss i.v.val.resPrime.val ((b.target.task w).hat (x ∘ Algebraic.H))
        (x ∘ Algebraic.P (b.target.task w) i.v) ≤ δ)).symm)

end
end ExactPrice.Issue
end
