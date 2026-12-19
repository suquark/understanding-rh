module
public import RH.Prices.Layer.StockContract
public import RH.Prices.Fractions.SpreadRows

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open scoped Classical
noncomputable section
namespace FiniteStock
variable {K I J T : Type} [Field K] {A : Rows K I} {B : Rows K J} {C : Rows K T}

lemma colocate (A : Rows K I) (x : Obj K J) (a : I) :
    ∀ᶠ p in A.rows, p (Obj.map (fun _ => a) x) = 0 := by
  obtain ⟨r,rfl⟩ := x.exists_rep
  rw [← Raw.map_obj]
  have h : (r.lay.map (fun _ => a)).At a r.val :=
    fun _ _ e => congrArg r.val (r.lay.separate (fun i => e i rfl))
  filter_upwards [A.laws.res (Obj.Res.pure (x:=1) (r:=r.map (fun _ => a)) one_ne_zero h.pure),
    A.laws.one,A.laws.nonneg (r.map (fun _ => a)).obj] with _ l w n
  exact le_antisymm (l.trans_eq w) n

variable [Fintype J]

theorem motion [Fintype I] (A : Rows K I) (f g : J → I) (r : Raw K J) (n : ℕ)
    (enough : bits r.X ≤ (n:ℝ)) :
    ∀ᶠ p in A.rows, p (Obj.map f r.obj) ≤
      p (Obj.map g r.obj) + (∑ j, distTable p (f j) (g j)) * n := by
  by_cases z : r.obj = 0
  · filter_upwards [A.meaning] with p m
    rw [z,map_zero,map_zero]
    exact le_add_of_nonneg_right (mul_nonneg
      (Finset.sum_nonneg (fun _ _ => Rows.dNonneg m ..)) (Nat.cast_nonneg n))
  obtain ⟨x,_⟩ := r.exists_ne z
  have : Nonempty r.X := ⟨x⟩
  let c (i : J) (x : r.X) := (r.lay.coord i x).out
  have h (i : J) : r.lay.At i (c i) := (r.lay.at_coord i).then_apply _
  have k (y z : r.X) (e : ∀ i, c i y = c i z) : y = z := by
    refine r.lay.separate (fun i => ?_)
    rw [← r.lay.coord_eq_iff]
    simpa only [c,Layout.coord_out] using congrArg (r.lay.coord i) (e i)
  let w j := (Raw.edge K (f j) (g j) r.X).obj
  have nz j : w j ≠ 0 := Raw.edge_ne _ _ _ _
  have rel : ((Obj.map g r.obj)*(∏ j, w j)).Res (Obj.map f r.obj) :=
    relay r.val (r.lay.map g) (r.lay.map f) c f g
      (fun i => (h i).map g) (fun i => (h i).map f) k
  have e : ∀ᶠ p in A.rows, ∀ j, p (w j) ≤ distTable p (f j) (g j) * n := by
    refine eventually_all.mpr fun j => ?_
    let q := (Raw.edge K (f j) (g j) (Fin 2)).obj
    have use : (q^n).Res (w j) := by
      unfold q w
      rw [Raw.edge_label,Raw.edge_label,Raw.label_pow]
      exact Raw.label_le_bits K _ (by simpa [bits_fun,bits_two])
    filter_upwards [A.laws.res use,A.laws.pow q n] with p le eq
    rw [mul_comm]
    exact le.trans_eq eq
  have nzg : Obj.map g r.obj ≠ 0 := by simpa using z
  filter_upwards [A.laws.res rel,A.laws.mul nzg (Finset.prod_ne_zero_iff.mpr (fun j _ => nz j)),
    A.product Finset.univ w nz,e] with p le eq sum test
  rw [Finset.sum_mul]
  exact le.trans (eq.trans_le (add_le_add le_rfl
    (sum.trans_le (Finset.sum_le_sum fun j _ => test j))))

/-- To prove an affine comparison, contradict the survival of a fixed
positive gap on any refinement. A later extension retains that gap. -/
theorem prove_le (cl : Settled A.rows id) (l r : Line (Obj K I))
    (ok : ∀ B : Rows K I, B.rows ≤ A.rows → ∀ ε : ℝ, 0 < ε →
      (∀ᶠ p in B.rows, r.val p + ε ≤ l.val p) → False) :
    ∀ᶠ p in A.rows, l.val p ≤ r.val p := by
  refine cl.le (f:=l) (g:=r) ?_
  intro ε he
  by_contra h
  let G := A.rows ⊓ 𝓟 {p | r.val p + ε ≤ l.val p}
  have sub : G ≤ A.rows := inf_le_left
  have live : G.NeBot := by
    apply (frequently_iff_neBot (p:=fun p => r.val p + ε ≤ l.val p)).mp
    intro bad
    exact h (bad.mono (fun p v => le_of_not_ge v))
  let B : Rows K I := ⟨G,live,smaller A.laws sub,
    fun x => (A.cap x).imp fun _ m => m.filter_mono sub⟩
  exact ok B sub ε he (eventually_inf_principal.mpr (Eventually.of_forall fun _ u => u))
end FiniteStock
