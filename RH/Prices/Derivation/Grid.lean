module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Geometry.Grid.Scaffold
public import RH.Prices.Derivation.Core
@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open Tensor TensorPrice Finset Filter Topology
open scoped Classical BigOperators

/- A fixed bound at t=1 determines the entire mesh size. -/
namespace Frame
variable {ι : Type} [Fintype ι] (v : ι → Vec) {t : ℝ}

lemma bill_rate (S : Finset ι) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    billBound v S t ≤ Real.sqrt t * billBound v S 1 := by
  have lower : lossBound v t ≤ Real.sqrt t * lossBound v 1 := by
    unfold lossBound
    rw [one_mul, ← Real.sqrt_mul ht]
    apply Real.sqrt_le_sqrt
    gcongr
  have pair : pairBound v t ≤ Real.sqrt t * pairBound v 1 := by
    unfold pairBound
    linear_combination 3*lower
  unfold billBound
  simp only [mul_add, Finset.mul_sum]
  exact add_le_add (sum_le_sum fun _ _ => lower)
    (sum_le_sum fun _ _ => sum_le_sum fun _ _ => pair)

lemma loss_part (S : Finset ι) (u : ℝ) (hu : 0 ≤ u) :
    (∑ _i : ι, lossBound v u) ≤ billBound v S u := by
  apply le_add_of_nonneg_right
  refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
  unfold pairBound lossBound
  positivity
end Frame

/-- A dyadic length above the given cutoff, with at most one extra binary digit. -/
def nextBatch (n : ℕ) := Batch.of (Nat.log 2 n)

lemma nextBatch_ge (n : ℕ) : n ≤ (nextBatch n).n :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le

/-- No exponential overshoot when asking for a fine side at least t. -/
def fine (r : Batch) (t : ℕ) : Batch := nextBatch (t / r.side)

lemma fine_size (r : Batch) (t : ℕ) :
    t < N r (fine r t) ∧ N r (fine r t) ≤ 2 * max r.side t := by
  let k := t / r.side
  have he : N r (fine r t) = r.side * 2^(Nat.log 2 k + 1) := rfl
  rw [he]
  refine ⟨?_,?_⟩
  · rw [mul_comm, ← Nat.div_lt_iff_lt_mul r.side_pos]
    exact Nat.lt_pow_succ_log_self (by decide) k
  rw [pow_succ, ← mul_assoc, mul_comm (r.side * _)]
  by_cases h : k = 0
  · simp only [h,Nat.log_zero_right,pow_zero,mul_one]
    gcongr
    exact le_max_left .. 
  have hk := Nat.pow_log_le_self 2 h
  have low : r.side * 2^(Nat.log 2 k) ≤ t :=
    (Nat.mul_le_mul_left _ hk).trans (Nat.mul_div_le t _)
  gcongr
  exact low.trans (le_max_right ..)

end OAI.NumberTheory.Transcendence.Schanuel.Cube
namespace OAI.NumberTheory.Transcendence.Schanuel.Cube.Checked
open Tensor TensorPrice Finset Filter Topology
open scoped Classical BigOperators
section
variable {K S : Type} [Field K]
/-- A finite description of a neighbourhood. The lists are data, including
repeated bounds on the same object. Only pairs require two-sided tests. -/
structure Window (K S : Type) [Field K] where
  pairs : List (S × S)
  caps : List (Obj K S × ℝ)
  tol : ℝ
  scale : ℕ
  large : 2 ≤ (scale:ℝ)*tol

structure Outline (K : Type) [Field K] where
  B : Type
  [fintype : Fintype B]
  [nonempty : Nonempty B]
  b : B → Plane
  start : B
  stop : B
  unit : dist (b start) (b stop) = 1
  window : Window K B
  pins : Obj K B
  live : pins ≠ 0
  C : ℕ

attribute [instance] Outline.fintype Outline.nonempty

end
section
variable {K ι : Type} [Field K]
structure HeldCase (K ι : Type) [Field K] where
  γ : ℝ
  nn : 0 ≤ γ
  cap : ℚ
  v : ι → Plane
  T : Obj K ι
  fees : Finset (Obj K ι × ℚ)
  Y : Obj K ι
  sites : Finset ι
  η : ℝ
  pos : 0 < η

def HeldCase.y (c : HeldCase K ι) : ℝ := c.cap

def HeldCase.Q (c : HeldCase K ι) : Finset (Obj K ι × ℝ) :=
  c.fees.image fun w => (w.1,(w.2:ℝ))

/-- Only the target and requested outputs move to the tiles. -/
def HeldCase.L (c : HeldCase K ι) : Finset (Obj K ι) := insert c.T (c.Q.image Prod.fst)

lemma HeldCase.target (c : HeldCase K ι) : c.T ∈ c.L := Finset.mem_insert_self ..

/-- The auxiliary tensor is only read at remote sites. -/
def HeldCase.tests (c : HeldCase K ι) : Finset (Obj K ι × ℝ) :=
  insert (c.Y,c.y) c.Q

/-- Read the same finite list, in the same order, for both the
integer comparisons and their interpretation at a real price. -/
def HeldCase.charges (c : HeldCase K ι) := (insert (c.Y,c.cap) c.fees).toList

def HeldCase.columns (c : HeldCase K ι) :=
  c.charges.map fun w => (w.1,(w.2:ℝ))

lemma HeldCase.mem_columns (c : HeldCase K ι) {w : Obj K ι × ℝ} :
    w ∈ c.columns ↔ w ∈ c.tests := by
  simp only [columns,charges,List.mem_map,Finset.mem_toList,← Finset.mem_image]
  rw [Finset.image_insert]
  rfl

end

variable {K ι : Type} [Field K] [Fintype ι] (r b : Batch)
variable {r b}
namespace HeldCase

variable (c : HeldCase K ι)

/-- Axial edges need only a ceiling. The distances to far sites are two-sided. -/
def finite_window (r) :
    Window K (Boundary ι r) := by
  let V := fun x : Boundary ι r × Direction ι => (x.1, remote r x.2)
  let E := fun x : BP ι (r.side+1) × ι =>
    (Raw.edge K (anchor r x.1.val) (anchor r (x.1.val + step x.2 1)) (Fin 2)).obj
  let ceiling := fun x => (E x, dist (refPos r c.v (anchor r x.1.val))
    (refPos r c.v (anchor r (x.1.val + step x.2 1))))
  let shift := fun W : Obj K ι × ℝ => (Obj.map (far r) W.1, (r.n:ℝ) * W.2)
  let ε := stepError ι r
  let m := 2 * (r.n^3 * (Fintype.card ι + 1))
  have large : 2 ≤ (m:ℝ)*ε := by
    have rn := r.pos_real
    apply le_of_eq
    unfold m ε stepError Batch.h
    push_cast
    field_simp
  exact ⟨univ.toList.map V, univ.toList.map ceiling ++ c.columns.map shift, ε, m, large⟩

abbrev outline (r : Batch) : Outline K where
  B := Boundary ι r
  b := refPos r c.v
  start := anchor r 0
  stop := .inr none
  unit := ref_unit ..
  window := c.finite_window r
  pins := pinTable K ι r
  live := pow_ne_zero _ (prod_ne_zero_iff.mpr fun _ _ => Raw.label_ne _ _ _)
  C := budget ι r

/-- Coefficient of allowed distance to designated anchor, in bin units. -/
def allowance : ℝ :=
  Fintype.card (Corner ι) * (extent c.v + 1) + c.γ

lemma allowance_nonneg : 0 ≤ c.allowance := by
  have := extent_nonneg c.v
  have := c.nn
  unfold allowance; positivity

end HeldCase
section
namespace HeldCase

variable {K ι : Type} [Field K] [Fintype ι]

noncomputable def factor (c : HeldCase K ι) :=
  (2*c.allowance + 2 + 4*extent c.v)

noncomputable def cutoff (c : HeldCase K ι) (A : ℝ) :=
  max (c.factor) (max (16*c.factor*(Frame.billBound c.v c.sites 1 * A)^2)
    (4*(Fintype.card ι : ℝ) * c.γ))

/-- One coordinate bound covers the target and all its local corrections. -/
noncomputable def multiplier (c : HeldCase K ι) (w : ℕ) :=
  max (w:ℝ) (c.γ / c.η)

end HeldCase
end

end OAI.NumberTheory.Transcendence.Schanuel.Cube.Checked
