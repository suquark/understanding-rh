module
-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Tensor.Cost.Labels

/-! # Joining a pair of wires at their common site -/

public section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

lemma wiring.join {K S : Type} [Field K] (a b c : S) (X : Type) [Finite X] :
    ((Raw.edge K a b X).obj * (Raw.edge K b c X).obj).Res
      (Raw.edge K a c X).obj := by
  rw [← Raw.prod_obj,Obj.res_obj]
  let k (p : ((X × X) × (X × X)) × (X × X)) : K :=
    if (p.1.1.1,p.1.1.2,p.1.2.2) = (p.2.1,p.1.2.1,p.2.2) then 1 else 0
  refine ⟨k, Layout.pure_eq (M := (Layout.atom a X).prod (.wire b c X)) ?_ ?_, ?_⟩
  · exact fun _ _ _ e => ⟨e.1.1.1,e.1.1.2,e.1.2.2⟩
  · exact fun _ _ _ e => ⟨e.2.1,e.1.2.1,e.2.2⟩
  rintro ⟨x,y⟩
  change wire X K (x,y) = ∑ᶠ p : (X × X) × (X × X),
    wire X K p.1 * wire X K p.2 *
      if (p.1.1,p.1.2,p.2.2) = (x,p.2.1,y) then 1 else 0
  rw [finsum_eq_single _ ((x,x),(x,y))]
  · simp [wire]
  · rintro ⟨⟨i,j⟩,u,v⟩ h
    simp only [Prod.mk.injEq, wire]
    split_ifs with e g z <;> simp_all

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
