module
public import RH.Prices.Fractions.RecoverRows
public import RH.Prices.Sampling.FitBook
public import RH.Prices.Fit.FitFace
public import RH.Prices.Sampling.FitPull

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open scoped Classical
noncomputable section
namespace InsertRows
variable {K I J : Type} [Field K] {F : Filter (Obj K I → ℝ)} {G : Filter (Obj K J → ℝ)}

variable [Fintype I]

omit [Fintype I] in
lemma Rows.product (A : Rows K I) (s : Finset J) (v : J → Obj K I)
    (nz : ∀ j, v j ≠ 0) :
    ∀ᶠ p in A.rows, p (∏ j ∈ s, v j) = ∑ j ∈ s, p (v j) := by
  induction s using Finset.induction_on with
  | empty => simpa using A.laws.one
  | insert i s hi ih =>
    filter_upwards [A.laws.mul (nz i) (Finset.prod_ne_zero_iff.mpr (fun j _ => nz j)), ih]
      with p a b
    rw [Finset.prod_insert hi,Finset.sum_insert hi,← b]
    exact a

/-- A uniform upper bound on the diameter bounds the price of every
tensor separately. Send one copy of the shared bit along each ray. -/
theorem Rows.star (A : Rows K I) (a : I) :
    ∀ᶠ p in A.rows, p (coin K I) ≤ ∑ i, distTable p i a := by
  let r := Raw.label K (id : I → I) (Fin 2)
  let c (i : I) (x : I → Fin 2) := x i
  have h (i : I) : r.lay.At i (c i) := fun _ _ e => e i rfl
  have ret := relay r.val (r.lay.map (fun _ => a)) r.lay c id (fun _ => a)
    (fun i => (h i).map _) h (fun _ _ e => funext e)
  have atA : (r.lay.map (fun _ => a)).At a r.val :=
    fun _ _ e => congrArg r.val (r.lay.separate (fun i => e i rfl))
  let w (i : I) := (Raw.edge K i a (Fin 2)).obj
  have ww (i) : w i ≠ 0 := Raw.edge_ne _ _ _ _
  have pp : (r.map (fun _ => a)).obj ≠ 0 := by
    rw [Raw.map_obj]
    simp [r]
  filter_upwards [A.laws.res ret,A.product Finset.univ w ww,A.laws.res
    (Obj.Res.pure (x:=1) (r:=r.map (fun _ => a)) one_ne_zero atA.pure),A.laws.one,
    A.laws.mul pp (show (∏ i, w i) ≠ 0 from Finset.prod_ne_zero_iff.mpr (fun i _ => ww i))]
      with p u v x z m
  change p (coin K I) ≤ p ((r.map (fun _ => a)).obj * ∏ i, w i) at u
  change p (r.map (fun _ => a)).obj ≤ p 1 at x
  change p (coin K I) ≤ ∑ i, p (w i)
  simp only [id_eq] at m z
  rw [m,v] at u
  rw [z] at x
  exact u.trans (add_le_of_nonpos_left x)

theorem collect [Nonempty I] {V : Type*} {s : Filter V} [s.NeBot]
    (g : V → Rows K I) {b : ℝ}
    (top : ∀ᶠ j in s, (g j).sees (fun d => ∀ x y, d x y ≤ b)) :
    ∃ A : Rows K I, ∀ P : Distance I → Prop, A.sees P ↔ ∀ᶠ j in s, (g j).sees P := by
  obtain ⟨a⟩ := ‹Nonempty I›
  refine combine g ?_
  intro x
  refine ⟨(coinBits x : ℝ)*(∑ _ : I, b),?_⟩
  filter_upwards [top] with j t
  have e : ∀ᶠ p in (g j).rows, p (coin K I) ≤ ∑ _ : I, b := by
    filter_upwards [(g j).star a,t] with p r v
    exact r.trans (Finset.sum_le_sum fun i _ => v i a)
  exact ((g j).laws.covers e x).mono fun _ h => h.2

lemma smallerThan {η : ℝ} (h : 0 < η) :
    ∀ᶠ n : ℕ in atTop, 1 / ((n:ℝ)+1) ≤ η := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/η)
  filter_upwards [eventually_ge_atTop k] with n le
  rw [div_le_iff₀ (by positivity)]
  have r : (k:ℝ) ≤ n := by exact_mod_cast le
  linarith only [h,(div_lt_iff₀ h).mp hk,mul_le_mul_of_nonneg_left r h.le]

lemma ratBelow {t ε : ℝ} (t0 : 0 ≤ t) (he : 0 < ε) :
    ∃ r : ℚ, 0 ≤ r ∧ (r:ℝ) ≤ t ∧ t ≤ (r:ℝ) + ε := by
  obtain ⟨r,left,right⟩ := exists_rat_btwn (show t-ε < t by linarith)
  refine ⟨max r 0,le_max_right ..,?_,?_⟩
  · simpa using (show max (r:ℝ) 0 ≤ t from max_le right.le t0)
  · push_cast
    linarith only [left,le_max_left (r:ℝ) 0]

end InsertRows
