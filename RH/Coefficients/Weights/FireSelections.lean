module
public import RH.Coefficients.Weights.FireExtrusion
public import RH.Coefficients.Weights.FireSubset
import Mathlib.Data.Finset.Powerset

/-! Subset sums are the actual locations of the powers. Selecting the same
right power for several left indices is allowed by the duplicate rule. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor
open Filter
open scoped Classical
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.Cook
open Bose Panel
variable {Ω : Type*} {G : Filter Ω} {K : Type} [Field K] {v₀ : AbsoluteValue K ℝ}
  {R I J : Type} [CommRing R] (S : Cook R K G v₀) (rule : S.WireRule)

lemma scalar_extrude [Finite I] (a : I → Pair) (ha : ∀ i, Below (a i) 0)
    (free : ∃ i, a i = 0) (d : Pair) (hd : d.b < 0) :
    S.scalar 0 (extrude a d) = S.scalar 0 a + rule.quote d := by
  have h := S.cost_extrude_by (fun _ : Unit => 0) a (fun _ _ => 1) rule
    (fun i _ _ => ha i) (by
      rintro ⟨⟩
      obtain ⟨i,hi⟩ := free
      exact ⟨i,hi,coord_unit.symm⟩) hd
  have f : (Sum.elim (fun _ _ => (1:R)) (fun _ _ => 1) : I ⊕ I → Unit → R) =
      fun _ _ => (1:R) := by funext i; cases i <;> rfl
  rw [f,Fintype.card_unit,one_smul] at h
  exact h

def selection (a : I → Pair) (s : Finset I) (r : ↥s.powerset) : Pair :=
  ∑ i ∈ r.val, a i

private lemma selection_insert (a : I → Pair) (s : Finset I) (k : I) (hk : k ∉ s) :
    S.scalar 0 (selection a (insert k s)) =
      S.scalar 0 (extrude (selection a s) (a k)) := by
  apply le_antisymm
  · refine S.cost_mono_reindex fun r => ?_
    have sub : r.val.erase k ⊆ s := by
      intro i hi
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
      exact (Finset.mem_insert.mp (Finset.mem_powerset.mp r.prop mem)).resolve_left ne
    let q : ↥s.powerset := ⟨r.val.erase k,Finset.mem_powerset.mpr sub⟩
    by_cases h : k ∈ r.val
    · exact ⟨.inr q,Finset.sum_erase_add _ _ h,rfl⟩
    · refine ⟨.inl q,?_,rfl⟩
      change (∑ i ∈ r.val.erase k, a i) = ∑ i ∈ r.val, a i
      rw [Finset.erase_eq_of_notMem h]
  · refine S.cost_mono_reindex ?_
    rintro (r|r)
    · exact ⟨⟨r.val,Finset.mem_powerset.mpr
        ((Finset.mem_powerset.mp r.prop).trans (Finset.subset_insert _ _))⟩,rfl,rfl⟩
    · have sub := Finset.mem_powerset.mp r.prop
      have ne : k ∉ r.val := fun h => hk (sub h)
      refine ⟨⟨insert k r.val, Finset.mem_powerset.mpr
        (Finset.insert_subset_insert k sub)⟩,?_,rfl⟩
      change (∑ i ∈ insert k r.val, a i) = (∑ i ∈ r.val, a i) + a k
      rw [Finset.sum_insert ne,add_comm]

lemma selection_cost (a : I → Pair) (ha : ∀ i, (a i).b < 0) (s : Finset I) :
    S.scalar 0 (selection a s) = ∑ i ∈ s, rule.quote (a i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    refine S.scalar_base _ _ fun r => ?_
    have e := Finset.Subset.antisymm (Finset.mem_powerset.mp r.prop) (Finset.empty_subset _)
    simp [selection,e]
  | @insert k s hk ih =>
    rw [S.selection_insert a s k hk,S.scalar_extrude rule _ _ _ _ (ha k),
      ih,Finset.sum_insert hk,add_comm]
    · intro r
      rcases Finset.eq_empty_or_nonempty r.val with eq|ne
      · exact .inl (by simp [selection,eq])
      · refine .inr ?_
        change Pair.bLinear (∑ i ∈ r.val, a i) < 0
        rw [map_sum]
        exact Finset.sum_neg (fun i _ => ha i) ne
    · exact ⟨⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _)⟩,by simp [selection]⟩

/-- Lowering at a fixed site requires only the local rule for a single tap.
No supporting hyperplane or new convex combination is used. -/
lemma scalar_lower [Finite I] [Finite J] (a : I → Pair) (b : J → Pair)
    (cover : ∀ i, ∃ j, (a i).site = (b j).site ∧ (a i).b ≤ (b j).b) :
    S.scalar 0 a ≤ S.scalar 0 b := by
  refine S.cost_mono fun i => ?_
  obtain ⟨j,site,score⟩ := cover i
  have hb := model_taps (fun _ : Unit => 0) b (fun _ _ => (1:R)) j
  have moved := hb.lower score
  rw [show Pair.mk (b j).site (a i).b = a i from Pair.ext site.symm rfl] at moved
  exact moved

lemma compare_selections [Fintype I] [Fintype J] (a : I → Pair) (b : J → Pair)
    (ha : ∀ i, (a i).b < 0) (hb : ∀ j, (b j).b < 0) (cover : SubsetCover a b) :
    (∑ i, rule.quote (a i)) ≤ ∑ j, rule.quote (b j) := by
  rw [← S.selection_cost rule a ha,← S.selection_cost rule b hb]
  refine S.scalar_lower _ _ fun r => ?_
  obtain ⟨s,h⟩ := cover r.val
  exact ⟨⟨s,Finset.mem_powerset.mpr (Finset.subset_univ _)⟩,h⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.Cook
end
