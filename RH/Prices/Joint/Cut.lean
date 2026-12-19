module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Layout.Layout
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import RH.Prices.Joint.Exterior

/-! Interior degree j yields the forward cost from level j to j+1
and the backward cost from level j to j-1. -/
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint

open OAI.NumberTheory.Transcendence.Tensor Real

variable {A Y R K : Type} [Field K] [Fintype A]

@[expose] public section

/-- Relative to input tensor `T`, the output `U` has the following diagram.
Its legs `i` and `s` attach to one vertex, and leg `t` to another. Also at
this second vertex: the `j` leg of tensor `T`. The wire connecting the two
vertices has alphabet `B`; the vertices apply integral maps.

Additionally we have the size bound `d * log (#B / #R) ≤ c` (the shift). -/
def HasCut (v : AbsoluteValue K ℝ) (T : A × Y → K)
    (U : (A × Y) × (R × R) → K) (d c : ℝ) : Prop :=
  ∃ (B : Type) (_ : Fintype B) (_ : Nonempty B) (f g : A → R → B → K),
    (∀ i s k, v (f i s k) ≤ 1) ∧ (∀ j t k, v (g j t k) ≤ 1) ∧
    d * (log (Nat.card B) - log (Nat.card R)) ≤ c ∧
    ∀ i y s t, U ((i,y),s,t) = ∑ j, T (j,y) * (∑ k, f i s k * g j t k)

/-- Swap the legs of the additional wire. -/
def flipWire {X : Type} (U : X × (R × R) → K) : X × (R × R) → K :=
  fun z => U (z.1,z.2.swap)

end

variable (v : AbsoluteValue K ℝ)

lemma v_create {Q b : ℕ} (i : Fin Q) (u : Level Q (b+1)) (s : Level Q b) :
    v (create K i u s) ≤ 1 := by
  unfold create
  split <;> simp [sign]

lemma v_contract {Q b : ℕ} (j : Fin Q) (u : Level Q b) (s : Level Q (b+1)) :
    v (contract K j u s) ≤ 1 := by
  unfold contract
  split <;> simp [sign]

@[expose] public noncomputable def increment (Q : ℕ) (d : ℝ) (j : ℕ) :=
  d * (log (Nat.card (Level Q (j+1))) - log (Nat.card (Level Q j)))

public lemma bottom_cost (Q : ℕ) (d : ℝ) :
    increment Q d 0 = d * log Q := by
  simp [increment,Nat.card_eq_fintype_card]

public lemma top_cost (Q : ℕ) (d : ℝ) :
    -increment (Q+1) d Q = d * log (Q+1:ℕ) := by
  simp [increment,Nat.card_eq_fintype_card,Nat.choose_succ_self_right]

public theorem both_cuts (T : A × Y → K) {d : ℝ}
    (b : ℕ) (hb : b + 2 ≤ Fintype.card A) :
    ∃ (R : Type) (_ : Fintype R) (_ : Nonempty R)
      (U V : (A × Y) × (R × R) → K),
      U + flipWire V = tmul T (wire R K) ∧
      HasCut v T U d (increment (Fintype.card A) d (b+1)) ∧
      HasCut v T V d (-increment (Fintype.card A) d b) := by
  classical
  let Q := Fintype.card A
  let e := Fintype.equivFin A
  change b+2 ≤ Q at hb
  let R := Level Q (b+1)
  let U : (A × Y) × (R × R) → K := fun ((i,y),s,t) =>
    ∑ j, T (j,y) * (contract (b:=b+1) K (e j) * create (b:=b+1) K (e i)) t s
  let V : (A × Y) × (R × R) → K := fun ((i,y),s,t) =>
    ∑ j, T (j,y) * (create (b:=b) K (e i) * contract (b:=b) K (e j)) s t
  refine ⟨R, inferInstance, nonempty_Level (by omega), U, V, ?_, ?_, ?_⟩
  · funext ⟨⟨i,y⟩,s,t⟩
    dsimp [flipWire, U, V]
    simp only [← Finset.sum_add_distrib, ← mul_add]
    rw [Finset.sum_eq_single i]
    · rw [← Matrix.add_apply, anticommutator]
      simp [Matrix.one_apply, wire, eq_comm]
    · intro j _ hj
      rw [← Matrix.add_apply, anticommutator]
      simp [Ne.symm hj]
    · simp
  · refine ⟨Level Q (b+2), inferInstance, nonempty_Level hb,
      (fun i s k => create K (e i) k s), (fun j t k => contract K (e j) t k),
      (fun _ _ _ => v_create ..), (fun _ _ _ => v_contract ..), le_rfl, ?_⟩
    intro i y s t
    refine Finset.sum_congr rfl fun j _ => congrArg (T (j,y) * ·) ?_
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  · exact ⟨Level Q b, inferInstance, nonempty_Level (by omega),
      (fun i s k => create K (e i) s k), (fun j t k => contract K (e j) k t),
      (fun _ _ _ => v_create ..), (fun _ _ _ => v_contract ..), by unfold increment;rw [← mul_neg,neg_sub], fun _ _ _ _ => rfl⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
