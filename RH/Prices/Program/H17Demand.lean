-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Prices.Program.H17Debit

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
open Filter Real Certified Certified.Watch
open scoped Classical Pointwise
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth

variable {K : Subfield ℂ} [NumberField K] {S : Finset Plane}

variable {v : FinPlace K} {G : Filter (Money K)} {x : Obj K S} {r s : Cost K}

/-- For each excluded price we have an exact tree with the stated path bound.
Intersecting two conditions takes the union of the two finite families. -/
def unpaid (G : Filter (Money K)) (v : FinPlace K) (x : Obj K S) (r : Cost K) : Filter (Money K) where
  sets := {A | ∀ (I : Type) [Finite I] (L : Layout S I) (T : I → K),
    x = (Raw.of L T).obj →
    ∃ C : Finset (LeafCut.Tree (I → K)), ∀ᶠ p in G, p ∈ A ∨
        ∃ a ∈ C, LeafCut.value a = T ∧ LeafCut.paid v L p (r p) a}
  univ_sets := fun _ _ _ _ _ => ⟨∅,Eventually.of_forall fun p => Or.inl (Set.mem_univ p)⟩
  sets_of_superset := by
    intro A B h sub I _ L T e
    obtain ⟨C,u⟩ := h _ L T e
    exact ⟨C,u.mono fun _ => Or.imp (@sub _) id⟩
  inter_sets := by
    intro A B a b I _ L T e
    obtain ⟨C,u⟩ := a _ L T e
    obtain ⟨D,w⟩ := b _ L T e
    refine ⟨C ∪ D, ?_⟩
    filter_upwards [u,w] with p l m
    rcases l with l|paid
    · rcases m with m|paid
      · exact Or.inl ⟨l,m⟩
      refine Or.inr ?_
      obtain ⟨U,h,r⟩ := paid
      exact ⟨U,Finset.mem_union_right _ h,r⟩
    refine Or.inr ?_
    obtain ⟨U,h,r⟩ := paid
    exact ⟨U,Finset.mem_union_left _ h,r⟩

lemma unpaid_le (G : Filter (Money K)) (v : FinPlace K) (x : Obj K S) (r : Cost K) :
    unpaid G v x r ≤ G := by
  intro A h I _ L T e
  exact ⟨∅,(show ∀ᶠ p in G, p ∈ A from h).mono fun _ h => Or.inl h⟩

lemma settle (done : ∀ᶠ _ in unpaid G v x r, False) : Credit G v x r := by
  intro I _ L T e
  obtain ⟨C,u⟩ := done _ L T e
  exact ⟨C,u.mono fun _ h => h.resolve_left id⟩

/-- A finite family valid under an additional condition rules out that
condition among the prices still unpaid. Intersecting these exclusions
takes a finite union of the witnessing families. -/
lemma absent {P : Money K → Prop}
    (paid : Credit (G ⊓ Filter.principal {p | P p}) v x r) :
    ∀ᶠ p in unpaid G v x r, ¬ P p := by
  intro I _ L T e
  obtain ⟨C,h⟩ := paid _ L T e
  refine ⟨C,(eventually_inf_principal.mp h).mono fun p yes => ?_⟩
  by_cases hp : P p
  · exact Or.inr (yes hp)
  · exact Or.inl hp

/-- The unknown part of a local price is a nonnegative integer
in units of 2h. The local order is fixed before any choices. -/
def quoteAt (v : FinPlace K) (h : ℝ) (j : Obj K S → ℕ) (i : Obj K S) :=
  signed v i + 2*h*(j i : ℝ)

/-- One supplied local comparison. The last field certifies a proposed
operation. Constructing the list never asks whether some operation exists. -/
structure Instruction (Z : Kit K) (S : Finset Plane) where
  place : FinPlace K
  out : Obj K S
  left : Obj K S
  right : Obj K S
  bit : Bool
  valid : acts Z place out left right (if bit then price S else fun _ => 0)

def Instruction.holds {Z : Kit K} (u : Instruction Z S) (v : FinPlace K)
    (F : Finset (Obj K S)) (p : Money K) (P : Obj K S → ℝ) (h : ℝ) : Prop :=
  u.place = v → u.out ∈ F → u.left ∈ F → u.right ∈ F →
    P u.out ≤ max (P u.left) (P u.right) + (if u.bit then price S p else 0) + 3*h

def Valid (Z : Kit K) (v : FinPlace K) (s : Finset (Obj K S)) (ops : Finset (Instruction Z S))
    (p : Money K) (P : Obj K S → ℝ) (h : ℝ) :=
  (∀ i ∈ s, P i ≤ height i p + signed v i + 2*h) ∧
  (∀ i ∈ s, ∀ j ∈ s, i*j ∈ s → |P (i*j) - (P i + P j)| ≤ 6*h) ∧
  (∀ u ∈ ops, u.holds v s p P h)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth
end
