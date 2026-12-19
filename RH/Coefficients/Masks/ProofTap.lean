module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Coefficients.Masks.ProofPath
import RH.Geometry.Approximation.Perturb
import RH.Geometry.Approximation.Cut

/-!
# Cost of adding taps

Upper increment bound starting with an arbitrary read. By
flattening out the read derivation we can pass to a pool of
summands. We perturb their placement intercepts and use the
path bound, then pass to the limit.
-/

open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose Filter
open scoped Topology
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.Setup

variable {R K L X J : Type} [CommRing R] [Field K]

/-- The row set consists of occurrences of taps. A path is one expansion
of the read as a sum of these taps. A sum takes pairs of paths, whereas
the maximum of two reads retains the alternatives from both sides. -/
private lemma paths {T : Bose R L X} {z : Signal R L X} {g : PL} (h : T.Read z g) :
    ∃ (Y I : Type) (_ : Finite Y) (_ : Finite I)
      (x : Y → Signal R L X) (r : Y → Pair) (s : I → Finset Y),
      (∀ y, T.Taps (x y) (r y)) ∧ (∀ i, (s i).Nonempty) ∧
      (∀ i, (∑ y ∈ s i, x y) = z) ∧ ∀ p, ∃ i, ∀ y ∈ s i, g p ≤ r y p := by
  induction h with
  | @tap z a ha =>
    exact ⟨Unit, Unit, inferInstance, inferInstance, fun _ => z, fun _ => a,
      fun _ => {()}, fun _ => ha, fun _ => Finset.singleton_nonempty _,
      fun _ => Finset.sum_singleton _ _, fun _ => ⟨(), fun _ _ => le_rfl⟩⟩
  | add _ _ ih ih' =>
    obtain ⟨Y, I, _, _, x, r, s, hx, hs, hz, hg⟩ := ih
    obtain ⟨Y', I', _, _, x', r', s', hx', _, hz', hg'⟩ := ih'
    refine ⟨Y ⊕ Y', I × I', inferInstance, inferInstance, Sum.elim x x', Sum.elim r r',
      fun i => (s i.1).disjSum (s' i.2), Sum.rec hx hx', ?_, ?_, ?_⟩
    · intro i
      obtain ⟨y, hy⟩ := hs i.1
      exact ⟨.inl y, Finset.inl_mem_disjSum.mpr hy⟩
    · intro i
      simp [Finset.sum_disjSum, hz, hz']
    · intro p
      obtain ⟨i, hi⟩ := hg p
      obtain ⟨j, hj⟩ := hg' p
      refine ⟨(i, j), ?_⟩
      rintro (y | y) hy
      · exact (min_le_left ..).trans (hi y (Finset.inl_mem_disjSum.mp hy))
      · exact (min_le_right ..).trans (hj y (Finset.inr_mem_disjSum.mp hy))
  | @sup _ g g' _ _ ih ih' =>
    obtain ⟨Y, I, _, _, x, r, s, hx, hs, hz, hg⟩ := ih
    obtain ⟨Y', I', _, _, x', r', s', hx', hs', hz', hg'⟩ := ih'
    refine ⟨Y ⊕ Y', I ⊕ I', inferInstance, inferInstance, Sum.elim x x', Sum.elim r r',
      Sum.elim (fun i => (s i).disjSum ∅) (fun j => (∅ : Finset Y).disjSum (s' j)),
      Sum.rec hx hx', ?_, ?_, ?_⟩
    · rintro (i | i) <;> simp [hs, hs']
    · rintro (i | i) <;> simp [hz, hz']
    · intro p
      rcases le_total (g p) (g' p) with h | h
      · obtain ⟨j, hj⟩ := hg' p
        refine ⟨.inr j, ?_⟩
        simpa [Sum.forall, PL.sup_apply, h] using hj
      · obtain ⟨i, hi⟩ := hg p
        refine ⟨.inl i, ?_⟩
        simpa [Sum.forall, PL.sup_apply, h] using hi
  | mono _ hle ih =>
    obtain ⟨Y, I, _, _, x, r, s, hx, hs, hz, hg⟩ := ih
    refine ⟨Y, I, inferInstance, inferInstance, x, r, s, hx, hs, hz, fun p => ?_⟩
    obtain ⟨i, hi⟩ := hg p
    exact ⟨i, fun y hy => (hle p).trans (hi y hy)⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.Setup
