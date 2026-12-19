module
public import RH.Prices.Program.H17Credit

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open OAI.NumberTheory.ExtendedRiemannHypothesis NumberField
open Filter Real Certified Certified.Watch
open scoped Classical Pointwise
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth

variable {K : Subfield ℂ} [NumberField K] {S : Finset Plane}

variable {v : FinPlace K} {G : Filter (Money K)} {A B : Type} [Finite A] [Finite B]
    {r s : Cost K} {x y : Obj K S} {Z : Kit K}

lemma largest (v : FinPlace K) (T : A → K) (hn : T ≠ 0) :
    ∃ a, T a ≠ 0 ∧ ∀ i, v.reading (T i) ≤ v.reading (T a) := by
  obtain ⟨b,hb⟩ := Function.ne_iff.mp hn
  let := Fintype.ofFinite A
  obtain ⟨a,_,top⟩ := Finset.univ.exists_max_image
    (fun j => v.reading (T j)) ⟨b,Finset.mem_univ _⟩
  refine ⟨a,?_,fun i => top i (Finset.mem_univ _)⟩
  intro e
  have le := top b (Finset.mem_univ _)
  rw [e,map_zero] at le
  exact hb (by simpa using le_bot_iff.mp le)

lemma highest (v : FinPlace K) (L : Layout S A) (T : A → K) (a : A)
    (top : ∀ i, v.reading (T i) ≤ v.reading (T a)) :
    topOrder v (Raw.of L T).obj = WithZero.log (v.reading (T a)) := by
  let := Fintype.ofFinite A
  rw [topOrder_of]
  exact congrArg WithZero.log (le_antisymm (Finset.sup_le fun i _ => top i)
    (Finset.le_sup (f:=fun j => v.reading (T j)) (Finset.mem_univ a)))

theorem Credit.enter (base : G ≤ paper Z) (hx : x ≠ 0) (h : Credit G v y r) :
    Credit G v (x*y) (fun p => r p + (height x p + signed v x)) := by
  obtain ⟨@⟨A,_,L,T⟩,rfl⟩ := x.exists_rep
  obtain ⟨@⟨B,_,M,V⟩,rfl⟩ := y.exists_rep
  obtain ⟨a,ha,top⟩ := largest v T (Raw.obj_ne.mp hx)
  let d := WithZero.log (v.reading (T a))
  apply adapt (L:=L.prod M) (T:=tmul T V)
  obtain ⟨C,hC⟩ := h _ M V rfl
  have valid (U : C) : ∀ᶠ p in G, U.val ≠ 0 →
      height (Raw.of (L.prod M) (tmul T U.val)).obj p =
        height (Raw.of L T).obj p + height (Raw.of M U.val).obj p := by
    by_cases e : U.val = 0
    · exact Eventually.of_forall fun _ n => (n e).elim
    let f := (Subtype.val : S → Plane)
    filter_upwards [(paper_mul Z ((Obj.map_eq_zero f _).not.mpr hx)
      ((Obj.map_eq_zero f (Raw.of M U.val).obj).not.mpr (Raw.obj_ne.mpr e))).filter_mono base] with p h
    intro _
    unfold height
    rw [show (Raw.of (L.prod M) (tmul T U.val)).obj =
      (Raw.of L T).obj * (Raw.of M U.val).obj from rfl, map_mul,h,add_mul]
  refine ⟨C.image (tmul T),?_⟩
  filter_upwards [hC,eventually_all.mpr valid] with p hp all q
  obtain ⟨U,hU,err,cost⟩ := hp (q-d)
  refine ⟨_,Finset.mem_image_of_mem _ hU,?_,?_⟩
  · intro i
    change v.reading (T i.1 * V i.2 - T i.1 * U i.2) ≤ _
    rw [← mul_sub,map_mul]
    have e : v.reading (T a) = WithZero.exp d :=
      (WithZero.exp_log (by simpa using ha)).symm
    exact (mul_le_mul' ((top i.1).trans_eq e) (err i.2)).trans_eq (by
      rw [← WithZero.exp_add]
      congr 1; omega)
  · intro nz
    have live : U ≠ 0 := by
      intro e
      apply nz
      funext i
      change T i.1 * U i.2 = 0
      rw [e,Pi.zero_apply,mul_zero]
    rw [all ⟨U,hU⟩ live]
    unfold signed
    rw [highest v L T a top]
    have c := cost live
    rw [Int.cast_sub] at c
    unfold d at c
    linarith only [c]

theorem Credit.leave (base : G ≤ paper Z) (hx : x ≠ 0) (h : Credit G v (x*y) r) :
    Credit G v y (fun p => r p - signed v x) := by
  obtain ⟨@⟨A,_,L,T⟩,rfl⟩ := x.exists_rep
  obtain ⟨a,ha,top⟩ := largest v T (Raw.obj_ne.mp hx)
  let d := WithZero.log (v.reading (T a))
  intro B _ M V ey
  subst y
  obtain ⟨C,hC⟩ := h _ (L.prod M) (tmul T V) rfl
  let atA (U : A × B → K) (i : B) := U (a,i) * (T a)⁻¹
  have valid (U : C) : ∀ᶠ p in G,
      height (Raw.of M (atA U)).obj p ≤ height (Raw.of (L.prod M) U.val).obj p := by
    have res : (Raw.of (L.prod M) U.val).obj.Res (Raw.of M (atA U)).obj := by
      apply Obj.res_obj.mpr
      exact Layout.res_pull_mul U.val (f:=fun i => (a,i))
        (fun _ _ _ h => ⟨L.refl _ _,h⟩) (M.pure_const _)
    filter_upwards [(paper_res Z (res.map Subtype.val)).filter_mono base] with p h
    exact mul_le_mul_of_nonneg_right h HeightCount.log_pos.le
  refine ⟨C.image atA,?_⟩
  filter_upwards [hC,eventually_all.mpr valid] with p hp all q
  obtain ⟨U,hU,err,cost⟩ := hp (q+d)
  refine ⟨_,Finset.mem_image_of_mem _ hU,?_,?_⟩
  · intro i
    rw [show V i - atA U i = (tmul T V (a,i) - U (a,i)) * (T a)⁻¹ by
      unfold atA; change _ = (T a*V i - U (a,i)) * _; field_simp,map_mul,map_inv₀]
    have e : v.reading (T a) = WithZero.exp d :=
      (WithZero.exp_log (by simpa using ha)).symm
    rw [e,← WithZero.exp_neg]
    exact (mul_le_mul' (err (a,i)) le_rfl).trans_eq (by
      rw [← WithZero.exp_add]
      congr 1; omega)
  · intro nz
    have live : U ≠ 0 := by
      intro e
      apply nz
      funext i
      simp [atA,e]
    have b := all ⟨U,hU⟩
    unfold signed
    rw [highest v L T a top]
    have c := cost live
    rw [Int.cast_add] at c
    unfold d at c
    linarith only [b,c]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth
end
