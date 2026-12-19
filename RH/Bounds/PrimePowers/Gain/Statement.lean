module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Bounds.PrimePowers.Gain.Bend
public import RH.Prices.Rules.ProductFormula

public import RH.Bounds.PrimePowers.Gain.Window
public import RH.Bounds.PrimePowers.Gain.Path
public import RH.Coefficients.Phase.Defs
public import RH.Bounds.PrimePowers.Sensors.Defs
public import RH.Bounds.PrimePowers.Low.Local
public import RH.Prices.Rules.Defs
public import RH.Digits.Arithmetic.Defs
public import RH.Analysis.Windows.Dirichlet

/-!
# The activation bound

This interface plays the role of r:activation, r:consequence and r:budgetB in
the proof of ERH's main theorem.

We bound the cost of adding a family `T` of new sensors. The hypothesis is a
local availability of gains at finite places (weighted by place weights and
the local lowering unit without the thermal factor). The willing places needn't
be the same across a sensor's positive window. Instead of stating an intermediary
derivative bound at every differentiability point as in r:activation, we assume
a robust gain condition and perform both the bend and differentiation internally.
Unlike the general form of r:budgetB we only need to compare to the zero profile.
-/

@[expose] public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

open Filter NumberField OAI.NumberTheory.Transcendence Tensor Arith Primes

/-- The interval contains N+2 equally spaced centers, including both endpoints.
Only entries indexed by the selected primes in a row are used. -/
structure Table (d u : ℝ) where
  ρ : ℝ
  δ : ℝ
  N : ℕ
  positive : 0 < ρ
  margin : 0 < δ
  fine : (u-d)/(N+1:ℝ) < d*ρ/2
  selected : Fin (N+2) → Finset Nat.Primes
  order : Nat.Primes → ℕ

namespace Table
variable {d u : ℝ} (A : Table d u)
/-- A single order for one prime throughout the entire window. -/
def request (t : Tent) (p : Nat.Primes) (g : PL) : Prop :=
  ∀ i, p ∈ A.selected i →
    ∀ P : Plane, P 0 ∈ Set.Icc d u →
      |Real.log (P 0) - Real.log (Bend.node d u A.N i)| ≤ A.ρ → t.W (P 0) + A.δ ≤ g P
end Table

def Row {d u : ℝ} (A : Table d u) (goal : ℝ) (i : Fin (A.N+2)) : Prop :=
  goal ≤ ∑ p ∈ A.selected i, A.order p * dLog p

/-- Root and gain conditions on the rational columns. -/
def Certified (allowed : Nat.Primes → Prop) {d u : ℝ} (goal : ℝ) (A : Table d u) : Prop :=
  (∀ i, Row A goal i) ∧ ∀ p i, p ∈ A.selected i → allowed p

/-- The requested coverage is fixed before changing any prices. -/
structure TagRequest where
  order : ℕ
  condition : PL → Prop
  margin : ℝ

noncomputable def Table.ticket {d u : ℝ} (A : Table d u) (t : Tent) (p : Nat.Primes) : TagRequest :=
  ⟨A.order p,A.request t p,A.δ/2⟩

/-- One common finite column set for all sampled rows, including repeated outputs. -/
def primeKeys {I : Type} [Fintype I] (selected : I → Finset Nat.Primes) : Finset Nat.Primes :=
  Finset.univ.biUnion selected

/-- Missing primes receive coefficient zero. A repeated prime retains its order in each row. -/
def primeCode (D selected : Finset Nat.Primes) (order : Nat.Primes → ℕ) (p : D) : ℕ :=
  if p.val ∈ selected then order p.val else 0

/-- Read one witness per index. An empty finite family needs no default table. -/
lemma collect_tables {I : Type} [Fintype I] {X : I → Type} {p : ∀ i, X i → Prop}
    (h : ∀ i, ∃ x, p i x) : ∃ t : ∀ i, X i, ∀ i, p i (t i) := by
  classical
  have aux (s : Finset I) : Nonempty (∀ i ∈ s, {x // p i x}) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun i hi => False.elim ((Finset.notMem_empty i) hi)⟩
    | @insert i s _ ih =>
      obtain ⟨old⟩ := ih
      obtain ⟨x,hx⟩ := h i
      refine ⟨fun j hj => ?_⟩
      by_cases e : j = i
      · subst j
        exact ⟨x,hx⟩
      · exact old j ((Finset.mem_insert.mp hj).resolve_left e)
  obtain ⟨t⟩ := aux Finset.univ
  exact ⟨fun i => (t i (Finset.mem_univ i)).val,fun i => (t i (Finset.mem_univ i)).property⟩

/-- Only these two equations are queried at a place of residue characteristic p. -/
def Roots (A : Type) [Field A] (p : Nat.Primes) : Prop :=
  (∃ π : A, π ^ (p.val - 1) = -(p.val : A)) ∧
  (∃ s : A, s ^ (p.val ^ 2) = (p.val : A)⁻¹ ^ (p.val - 1))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
