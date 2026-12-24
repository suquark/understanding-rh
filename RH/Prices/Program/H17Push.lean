-- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
module
public import RH.Prices.Program.H17Credit

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight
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

lemma reading_le (v : FinPlace K) (L : Layout S A) {U : A → K} (nz : U ≠ 0) (i : A) :
    v.reading (U i) ≤ WithZero.exp (topOrder v (Raw.of L U).obj) := by
  obtain ⟨a,ha,top⟩ := largest v U nz
  rw [highest v L U a top,WithZero.exp_log (by simpa using ha)]
  exact top i

lemma signed_le (v : FinPlace K) (L : Layout S A) {U : A → K} (nz : U ≠ 0) {j : ℤ}
    (bound : ∀ i, v.reading (U i) ≤ WithZero.exp j) :
    signed v (Raw.of L U).obj ≤ (j:ℝ) * log v.step := by
  obtain ⟨a,ha,top⟩ := largest v U nz
  rw [signed,highest v L U a top]
  apply mul_le_mul_of_nonneg_right _ (log_nonneg v.one_lt_step.le)
  apply Int.cast_le.mpr
  apply WithZero.exp_le_exp.mp
  rw [WithZero.exp_log (by simpa using ha)]
  exact bound a

/-- Restore the removed factor on every leaf. Its geometric price and
log norm are added to the path bound. -/
theorem Credit.enter (base : G ≤ inCurrency Z) (hx : x ≠ 0) (h : Credit G v y r) :
    Credit G v (x*y) (fun p => r p + (height x p + signed v x)) := by
  obtain ⟨@⟨A,_,L,T⟩,rfl⟩ := x.exists_rep
  obtain ⟨@⟨B,_,M,V⟩,rfl⟩ := y.exists_rep
  apply adapt (L:=L.prod M) (T:=tmul T V)
  refine (h _ M V rfl).map (tmul T) ?_ _ ?_
  · intro U W
    funext i
    exact mul_add (T i.1) (U i.2) (W i.2)
  intro U
  by_cases e : U = 0
  · exact Eventually.of_forall fun _ n => (n (by funext i; simp [e])).elim
  let f := (Subtype.val : S → Plane)
  filter_upwards [(Currency.mul Z ((Obj.map_eq_zero f _).not.mpr hx)
    ((Obj.map_eq_zero f (Raw.of M U).obj).not.mpr (Raw.obj_ne.mpr e))).filter_mono base] with p mul nz
  refine ⟨e,?_⟩
  have norm := signed_le v (L.prod M) nz
    (j:=topOrder v (Raw.of L T).obj + topOrder v (Raw.of M U).obj) (fun i => by
      change v.reading (T i.1 * U i.2) ≤ _
      rw [map_mul,WithZero.exp_add]
      exact mul_le_mul' (reading_le v L (Raw.obj_ne.mp hx) _) (reading_le v M e _))
  rw [Int.cast_add] at norm
  unfold height signed at *
  rw [show (Raw.of (L.prod M) (tmul T U)).obj =
    (Raw.of L T).obj * (Raw.of M U).obj from rfl, map_mul,mul,add_mul]
  linarith! only [norm]

/-- Invert an insertion by evaluating at a largest entry. The division
subtracts its log norm from the path bound. -/
theorem Credit.leave (base : G ≤ inCurrency Z) (hx : x ≠ 0) (h : Credit G v (x*y) r) :
    Credit G v y (fun p => r p - signed v x) := by
  obtain ⟨@⟨A,_,L,T⟩,rfl⟩ := x.exists_rep
  obtain ⟨a,ha,top⟩ := largest v T (Raw.obj_ne.mp hx)
  intro B _ M V ey
  subst y
  let atA (U : A × B → K) (i : B) := U (a,i) * (T a)⁻¹
  have recovers : atA (tmul T V) = V := by
    funext i
    change T a * V i * (T a)⁻¹ = V i
    field_simp
  rw [← recovers,show (fun p => r p - signed v (Raw.of L T).obj) =
      (fun p => r p + -signed v (Raw.of L T).obj) by rfl]
  refine (h _ (L.prod M) (tmul T V) rfl).map atA ?_ _ ?_
  · intro U W
    funext i
    exact add_mul (U (a,i)) (W (a,i)) _
  intro U
  have res : (Raw.of (L.prod M) U).obj.Res (Raw.of M (atA U)).obj := by
    apply Obj.res_obj.mpr
    exact Layout.res_pull_mul U (f:=fun i => (a,i))
      (fun _ _ _ h => ⟨L.refl _ _,h⟩) (M.pure_const _)
  filter_upwards [(Currency.res Z (res.map Subtype.val)).filter_mono base] with p sub nz
  have live : U ≠ 0 := fun e => nz (by funext i; simp [atA,e])
  refine ⟨live,?_⟩
  have norm := signed_le v M nz
    (j:=topOrder v (Raw.of (L.prod M) U).obj - topOrder v (Raw.of L T).obj) (fun i => by
      rw [highest v L T a top,sub_eq_add_neg,WithZero.exp_add,WithZero.exp_neg,
        WithZero.exp_log (by simpa using ha)]
      unfold atA
      rw [map_mul,map_inv₀]
      exact mul_le_mul' (reading_le v (L.prod M) live _) le_rfl)
  rw [Int.cast_sub] at norm
  have le := mul_le_mul_of_nonneg_right sub HeightCount.log_pos.le
  unfold height signed at *
  linarith only [norm,le]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Envelope.FiniteRows.Depth
end
