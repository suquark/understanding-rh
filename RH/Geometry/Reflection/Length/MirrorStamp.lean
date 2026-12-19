module
public import RH.Geometry.Reflection.Length.MirrorTable

/-! Check the coefficients and the layout against the tensor of the original mirror estimate. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Envelope Unified Setting FiniteRows
open Certified Certified.Watch OneTarget Filter
open Certified.RationalRead.LocalBound.FiniteDemand
open PriceDescent PriceDescent.Window Thermal.Witness
open scoped Certified.RationalRead.Sparse
namespace ExactPrice.Residue.Room.Length
open RationalOnly Issue NumberField

open RationalRead

open DigitLabels TensorRate Reflection.Mirror
open scoped Classical
namespace Print
variable (q : ℕ) [Fact q.Prime] (n : ℕ) (K S : Finset Grid)
abbrev revealed := rawAfter q n (RationalRead.sites S) (RationalRead.sites K) revealSite

variable (pivot : S.Nonempty)

lemma entry (j : Fin (table q n K S).n) :
    entries q n K S pivot j = (revealed q n K S).val (convert q n K S j) := by
  have u (π : Equiv.Perm (Fin n)) :
      (∀ i : K, x q n K S j none ∘ π = x q n K S j (some i)) ↔
      (∀ i, (convert q n K S j).1 none ∘ π = (convert q n K S j).1 (some i)) := by
    rw [(realize K).surjective.forall]
    have a : (convert q n K S j).1 none = x q n K S j none :=
      convert_letters q n K S j none
    have b (i : K) : (convert q n K S j).1 (some (realize K i)) = x q n K S j (some i) :=
      convert_letters q n K S j (some i)
    simp only [a,b]
  have v (π : Equiv.Perm (Fin n)) :
      (∀ i : S, y q n K S j i = π) ↔
      (convert q n K S j).2 = fun _ => π := by
    rw [funext_iff, (realize S).surjective.forall]
    simp only [convert_orders]
  let π := y q n K S j (firstControl S pivot)
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single_of_mem π (Finset.mem_univ _)]
  · simp only [entries,tmul,← u π,← v π]
    unfold π
    split_ifs <;> rfl
  intro σ _ ne
  have different : (convert q n K S j).2 ≠ fun _ => σ :=
    fun e => ne (((v σ).mpr e) (firstControl S pivot)).symm
  simp only [tmul,different,ite_false,mul_zero]

lemma prints :
    (Raw.of ((table q n K S).layout.map Survey.site) (entries q n K S pivot)).obj =
      (revealed q n K S).obj := by
  refine Raw.obj_eq.mpr (.inl ⟨convert q n K S,?_,entry q n K S pivot⟩)
  let w := letters q n K
  let o := orders n S
  let X := w.table
  let Y := o.table
  let g := splitIndex X Y
  let r := pairIndex X Y
  intro a i j hij
  change (∀ s : Grid, Survey.site s = a → ∀ d, (gridProduct X Y).site d = s →
    pairColor X Y d i = pairColor X Y d j) at hij
  constructor
  · refine w.colors (start K) _ (start_index q n K) a (r i).1 (r j).1 ?_
    intro s hs l hl
    have h : (gridProduct X Y).site (g.symm (.inl l)) = s := by
      simpa [gridProduct,g] using hl
    have e := hij s hs _ h
    simp only [pairColor,g,Equiv.apply_symm_apply,Sum.elim_inl] at e
    exact e
  refine o.colors (finish S) _ (end_index n S) a (r i).2 (r j).2 ?_
  intro s hs l hl
  have h : (gridProduct X Y).site (g.symm (.inr l)) = s := by
    simpa [gridProduct,g] using hl
  have e := hij s hs _ h
  simp only [pairColor,g,Equiv.apply_symm_apply,Sum.elim_inr] at e
  exact e

theorem printed :
    (written q n K S pivot).name.val = (revealed q n K S).obj :=
  prints q n K S pivot

end Print

end ExactPrice.Residue.Room.Length
end
