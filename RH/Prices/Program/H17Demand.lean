module
public import RH.Prices.Program.H17Debit

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
open Filter Real Certified Certified.Watch
open scoped Classical Pointwise
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth

variable {K : Subfield ℂ} [NumberField K] {S : Finset Plane}

variable {v : FinPlace K} {G : Filter (Money K)} {x : Obj K S} {r s : Cost K}

/-- Intersecting two conditions concatenates two finite price lists.
Failure even on the empty condition is exactly a usable credit. -/
def unpaid (G : Filter (Money K)) (v : FinPlace K) (x : Obj K S) (r : Cost K) : Filter (Money K) where
  sets := {A | ∀ (I : Type) [Finite I] (L : Layout S I) (T : I → K),
    x = (Raw.of L T).obj →
    ∃ C : Finset (I → K), ∀ᶠ p in G, p ∈ A ∨ ∀ q : ℤ, ∃ U ∈ C, above v q T U ∧
        (U ≠ 0 → height (Raw.of L U).obj p + q * log v.step ≤ r p)}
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
      refine Or.inr fun q => ?_
      obtain ⟨U,h,r⟩ := paid q
      exact ⟨U,Finset.mem_union_right _ h,r⟩
    refine Or.inr fun q => ?_
    obtain ⟨U,h,r⟩ := paid q
    exact ⟨U,Finset.mem_union_left _ h,r⟩

lemma unpaid_le (G : Filter (Money K)) (v : FinPlace K) (x : Obj K S) (r : Cost K) :
    unpaid G v x r ≤ G := by
  intro A h I _ L T e
  exact ⟨∅,(show ∀ᶠ p in G, p ∈ A from h).mono fun _ h => Or.inl h⟩

lemma settle (done : ∀ᶠ _ in unpaid G v x r, False) : Credit G v x r := by
  intro I _ L T e
  obtain ⟨C,u⟩ := done _ L T e
  exact ⟨C,u.mono fun _ h => h.resolve_left id⟩

lemma under (r : Cost K) (paid : Credit G v x s) :
    ∀ᶠ p in unpaid G v x r, r p < s p := by
  intro I _ L T e
  obtain ⟨C,u⟩ := paid _ L T e
  refine ⟨C,u.mono ?_⟩
  intro p ok
  refine Or.imp_right (fun h q => ?_) (lt_or_ge (r p) (s p))
  obtain ⟨U,m,w,b⟩ := ok q
  exact ⟨U,m,w,fun n => (b n).trans h⟩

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
