-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Prices.Requests.DegreeStep

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open Filter Topology GridApprox Book Schedule Tensor.Tropical.Units
open OneTarget FinitePrice
open Certified.Watch
open scoped Classical Pointwise

namespace Certified.Kit.LocalSheet.Coupling
variable {K : Type} [Field K] (B : Kit K)

/-- All finite requests before choosing any lower bound. -/
def basic : Filter (Obj K Plane → ℝ) where
  sets := {P | ∃ S : Finset Plane, ∀ {T : Obj K Plane} (d : Sites T), S ⊆ d.P →
    ∀ r : Replies B d.X, ∀ᶠ w in atTop, r.price w ∘ Obj.map d.index ∈ P}
  univ_sets := ⟨∅,fun _ _ _ => Eventually.of_forall fun _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨S,h⟩ sub
    exact ⟨S,fun d inc r => (h d inc r).mono fun _ a => sub a⟩
  inter_sets := by
    rintro _ _ ⟨S,h⟩ ⟨U,k⟩
    exact ⟨S ∪ U,fun d inc r => (h d (Finset.subset_union_left.trans inc) r).and
      (k d (Finset.subset_union_right.trans inc) r)⟩

open Requests in
/-- Every finite request list has a row with the prescribed distances.
No lower-bound certificate is required for this feasibility statement. -/
theorem replies {I : Type} [Fintype I] [Nonempty I] (X : I → Plane)
    (seed : B.Seed) : Nonempty (Replies B X) := by
  let W := Requests B I
  let E := Finset.univ.image (fun p : I × I => edgeQuery K p.1 p.2)
  let s (w : W) := items w ∪ E
  have edge (w : W) (i j) : edgeQuery K i j ∈ s w :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩)
  have atoms (w : W) (i) (h : i ∈ s w) : Menu.Atom i := by
    rcases Finset.mem_union.mp h with a|u
    · exact Requests.atoms w i a
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp u
    exact Menu.atom _
  have feasible (w : W) : ∃ v : Point (↥(s w)), Tests X (s w) (asks w) 0 (paint (s w) v) := by
    apply (batch X (s w) (asks w)).exact_table
    intro η hη
    obtain ⟨a,x,ix,rep,_,book⟩ := number (atoms w) (edge w) (valid w)
    obtain ⟨δ,hδ,small⟩ := exists_rat_btwn (show 0 < η/4 by positivity)
    choose u close using fun i => Metric.denseRange_iff.mp Survey.dense (X i) _
      (show 0 < η/4 by positivity)
    obtain ⟨y,pass⟩ := seed u δ (by exact_mod_cast hδ) a x rep
    refine ⟨_,book y pass.1 pass.2.1 pass.2.2.1 _ _ hη.le (fun i j => ?_)⟩
    have k := shift_dist (close i) (close j)
    have f := pass.2.2.2 i j
    change |y (a.edge i j) - dist (Survey.site (u i)) (Survey.site (u j))| ≤ (δ:ℝ) at f
    exact abs_le.mpr (by constructor <;> linarith only [small,abs_le.mp k,abs_le.mp f])
  choose v h using feasible
  exact ⟨Replies.ofPages s v h (fun i hi => (Requests.add i hi).mono
    fun _ a => Finset.mem_union_left _ a)⟩

theorem live (seed : B.Seed) : (basic B).NeBot := by
  rw [Filter.neBot_iff,Ne,← Filter.empty_mem_iff_bot]
  rintro ⟨S,h⟩
  let d := Sites.add (1 : Obj K Plane) S
  obtain ⟨r⟩ := replies B d.X seed
  exact (h d (Sites.subset _ _) r).exists.choose_spec

lemma positive : ∀ᶠ p in basic B, ∀ x, 0 ≤ p x :=
  ⟨∅,fun _ _ r => Eventually.of_forall fun w _ => r.nn w _⟩

lemma bounded (x : Obj K Plane) : ∀ᶠ p in basic B, p x ≤ cap x := by
  let a := root x
  refine ⟨a.P,fun d inc r => ?_⟩
  let f := d.index ∘ a.X
  have here (j : a.SlotOf) : d.X (f j) = a.X j := d.site (inc (a.order j).property)
  have eq : Obj.map f a.lift = Obj.map d.index x := by
    unfold f
    rw [← Obj.map_map,a.place]
  have h := r.cap_on a.origin f a.lift (fun i => dist (a.X i) (a.X a.origin))
    fun i => Eventually.of_forall fun w => by rw [r.two,here,here]
  rw [eq] at h
  exact h

end Certified.Kit.LocalSheet.Coupling
end
