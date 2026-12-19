module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Layout.Restrictions

/-! One integer kernel for ordinary restrictions and every finite place.
For each site, compare the visible coordinates using the selected rearrangement.
If no site reads the index, the requested sum is a scalar multiple. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Layout
open scoped Classical

variable {X Y I J F S : Type} [Fintype F] {L : Layout S X} {M : Layout S Y}
    (g : I → S) (e : F ↪ J) (f : F → X → Y)

def selector [Fintype I] (M : Layout S Y) (z : (Y × (I → J)) × X) : ℤ :=
  if Nonempty I then
    if ∀ a, ∃ i, e i = z.1.2 a ∧ M.rel (g a) z.1.1 (f i z.2) then 1 else 0
  else Fintype.card F

lemma selector_pure [Fintype I] (hf : ∀ i, L.Local M (f i)) :
    ((M.prod (Layout.shared g J)).prod L).Pure (selector g e f M) := by
  rcases isEmpty_or_nonempty I with h|h
  · apply (pure_const _ (Fintype.card F : ℤ)).congr
    intro z
    rw [selector,ite_eq_right (not_nonempty_iff.mpr h)]
  let ok (a : I) (z : (Y × (I → J)) × X) :=
    ∃ i, e i = z.1.2 a ∧ M.rel (g a) z.1.1 (f i z.2)
  have eq : selector g e f M = fun z => ∏ a, if ok a z then (1:ℤ) else 0 := by
    funext z
    rw [selector,ite_eq_left h]
    exact (Fintype.prod_boole (M₀:=ℤ) (p:=fun a => ok a z)).symm
  rw [eq]
  refine Layout.pure_prod fun a _ => Layout.At.pure (s:=g a) ?_
  intro z w rel
  refine if_congr ?_ rfl rfl
  dsimp only [ok]
  rw [rel.1.2 a rfl]
  refine exists_congr fun i => and_congr_right fun _ => ?_
  have right := hf i (g a) rel.2
  exact ⟨fun c => M.trans (M.symm rel.1.1) (M.trans c right),
    fun c => M.trans rel.1.1 (M.trans c (M.symm right))⟩

omit [Fintype F] in
lemma selector_visible [Nonempty I] (hm : M.supp ⊆ Set.range g) (x : X) (y : Y) (j : J) :
    (∀ a, ∃ i, e i = j ∧ M.rel (g a) y (f i x)) ↔ ∃ i, e i = j ∧ y = f i x := by
  constructor
  · intro hx
    obtain ⟨i,hi,_⟩ := hx (Classical.arbitrary I)
    refine ⟨i,hi,M.separate fun a => ?_⟩
    by_cases ha : a ∈ M.supp
    · obtain ⟨p,rfl⟩ := hm ha
      obtain ⟨l,hl,R⟩ := hx p
      obtain rfl := e.injective (hl.trans hi.symm)
      exact R
    exact M.rel_of_notMem ha _ _
  · rintro ⟨i,hi,rfl⟩ a
    exact ⟨i,hi,M.refl ..⟩

lemma selector_sum {K : Type} [CommRing K] [Fintype I] [Fintype J] [Fintype Y]
    (hm : M.supp ⊆ Set.range g) (T : Y → K) (x : X) :
    (∑ i, T ∘ f i) x = ∑ᶠ t, tmul T (Tensor.shared I J K) t * (selector g e f M (t,x) : K) := by
  rw [finsum_eq_sum_of_fintype,Finset.sum_apply,Fintype.sum_prod_type]
  rcases isEmpty_or_nonempty I with h|h
  · have eq (i : F) : T (f i x) = ∑ y, T y := by
      symm
      exact Fintype.sum_eq_single (f i x) (fun y hy => False.elim (hy (M.separate fun a =>
        M.rel_of_notMem (fun u => (hm u).elim fun b _ => isEmptyElim b) _ _)))
    simp [tmul_apply,Tensor.shared,selector,not_nonempty_iff.mpr h,eq,← Finset.sum_mul,mul_comm]
  · simp only [tmul_apply,mul_assoc,←Finset.mul_sum,Layout.sum_shared_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [selector,ite_eq_left h,selector_visible g e f hm]
    refine Fintype.sum_of_injective e e.injective _ _ ?_ ?_
    · intro j hj
      simp [fun i => show e i ≠ j from fun eq => hj ⟨i,eq⟩]
    · intro i
      simp [e.injective.eq_iff,mul_ite]

end OAI.NumberTheory.Transcendence.Tensor.Layout
