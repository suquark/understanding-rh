-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Prices.Program.H17Push

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
open Filter Real Certified Certified.Watch
open scoped Classical Pointwise
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth

variable {K : Subfield ℂ} [NumberField K] {S : Finset Plane}

variable {v : FinPlace K} {G : Filter (Money K)} {A B : Type} [Finite A] [Finite B]
    {r s : Cost K} {x y z : Obj K S} {Z : Kit K}

def acts (Z : Kit K) (v : FinPlace K) (x y z : Obj K S) (c : Cost K) :=
  ∀ {G : Filter (Money K)}, G ≤ inCurrency Z → ∀ t : Obj K S,
    ∀ {r s : Cost K}, Credit G v (y*t) r → Credit G v (z*t) s →
      Credit G v (x*t) (fun p => max (r p) (s p) + c p)

lemma binary (Z : Kit K) (v : FinPlace K) (L : Layout S A) (T V : A → K) :
    acts Z v (Raw.of L (T+V)).obj (Raw.of L T).obj (Raw.of L V).obj (price S) := by
  intro G base t r s h k
  obtain ⟨@⟨B,_,M,W⟩,rfl⟩ := t.exists_rep
  let N := L.prod M
  apply adapt (L:=N) (T:=tmul (T+V) W)
  obtain ⟨C,f⟩ := h _ N (tmul T W) rfl
  obtain ⟨D,g⟩ := k _ N (tmul V W) rfl
  refine ⟨(C ×ˢ D).image (fun a => LeafCut.Tree.join a.1 a.2),?_⟩
  filter_upwards [f,g] with p first second
  obtain ⟨a,ha,ea,pa⟩ := first
  obtain ⟨b,hb,eb,pb⟩ := second
  refine ⟨.join a b,Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩,?_,?_⟩
  · rw [LeafCut.value,ea,eb]
    funext i
    exact (add_mul (T i.1) (V i.1) (W i.2)).symm
  rw [LeafCut.paid,add_sub_cancel_right]
  exact ⟨pa.mono (le_max_left ..),pb.mono (le_max_right ..)⟩

/-- An integral kernel acts on the individual summands before any norm test. -/
lemma kernel {A : Type} (Z : Kit K) (v : FinPlace K) [Fintype A]
    (L : Layout S A) (M : Layout S B) (T : A → K) (f : A × B → K)
    (hf : (L.prod M).Pure f) (hi : ∀ i, v.reading (f i) ≤ 1) :
    let x := (Raw.of L T).obj
    acts Z v (Raw.of M (fun b => ∑ i, T i * f (i,b))).obj x x (fun _ => 0) := by
  intro x G base t r s h _
  obtain ⟨@⟨I,_,N,W⟩,rfl⟩ := t.exists_rep
  let F (U : A × I → K) (b : B × I) := ∑ i, U (i,b.2) * f (i,b.1)
  apply adapt (L:=M.prod N) (T:=tmul (fun b => ∑ i, T i * f (i,b)) W)
  rw [show tmul (fun b => ∑ i, T i * f (i,b)) W = F (tmul T W) by
    funext i; simp [F,Finset.sum_mul,mul_right_comm (T _) _ (W _)]]
  have input := (h.weaken (s:=fun p => max (r p) (s p))
    (Eventually.of_forall fun _ => le_max_left ..)) _ (L.prod N) (tmul T W) rfl
  refine input.map F ?_ (fun _ => 0) ?_
  · intro U V
    funext i
    simp [F,add_mul,Finset.sum_add_distrib]
  intro U
  have res : (Raw.of (L.prod N) U).obj.Res (Raw.of (M.prod N) (F U)).obj := by
    apply Obj.res_obj.mpr
    exact Layout.res_pull_contract (L := L.prod N) (M := M.prod N) (N := L) U
      (f := fun t => (t.2,t.1.2))
      (g := fun t => f (t.2,t.1.1)) (fun _ _ _ h => ⟨h.2,h.1.2⟩)
      (hf.pull (M := (M.prod N).prod L) (f := fun t => (t.2,t.1.1)) (fun _ _ _ h => ⟨h.2,h.1.1⟩))
  filter_upwards [(Currency.res Z (res.map Subtype.val)).filter_mono base] with p sub nz
  have live : U ≠ 0 := fun e => nz (by funext i; simp [F,e])
  refine ⟨live,?_⟩
  rw [add_zero]
  apply add_le_add (mul_le_mul_of_nonneg_right sub HeightCount.log_pos.le)
  apply signed_le v (M.prod N) nz
  intro i
  unfold F
  generalize (Finset.univ : Finset A) = e
  induction e using Finset.induction_on with
  | empty => simp
  | insert j e h ih =>
    rw [Finset.sum_insert h]
    apply (v.reading.map_add _ _).trans
    rw [map_mul]
    exact max_le ((mul_le_mul' (reading_le v (L.prod N) live _) (hi _)).trans_eq (mul_one _)) ih

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth
end
