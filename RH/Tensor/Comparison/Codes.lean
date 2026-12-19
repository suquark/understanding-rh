module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Comparison.Mask

/-! Closure and finite description of integral masks. A product of masks
    is a single mask, even after changing the names of input and output indices. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open Tensor
open scoped Classical Pointwise

variable {K S : Type} [Field K] {r s t u : Raw K S}

lemma Mask.reindex (h : Mask r s) (a : t.obj = r.obj) (b : u.obj = s.obj) :
    Mask t u := by
  by_cases hu : u.obj = 0
  · exact ⟨fun _ => 0, Layout.pure_const _ _, fun _ => Or.inl rfl,
      fun i => by simp [Raw.obj_zero.mp hu]⟩
  have ht : t.obj ≠ 0 := a ▸ h.res.ne (b ▸ hu)
  obtain ⟨e,he,ve⟩ := Raw.iso_of a ht
  obtain ⟨d,hd,vd⟩ := Raw.iso_of b hu
  obtain ⟨k,hk,bk,ek⟩ := h
  refine ⟨fun p => k (e p.1,d p.2), hk.pull (M := t.lay.prod u.lay)
    (f := fun p => (e p.1,d p.2)) (fun i _ _ h => ⟨he i h.1,hd i h.2⟩),fun _ => bk _,?_⟩
  let _ := Fintype.ofFinite t.X
  let _ := Fintype.ofFinite r.X
  intro j
  rw [vd,ek,finsum_eq_sum_of_fintype,finsum_eq_sum_of_fintype]
  simpa only [ve] using (Equiv.sum_comp e (fun i => r.val i * (k (i,d j) : K))).symm

end OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
