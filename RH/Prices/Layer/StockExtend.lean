module
public import RH.Prices.Fractions.ConvexRows
public import RH.Geometry.Grid.Displacement

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open scoped Classical
noncomputable section
namespace FiniteStock
variable {K I J T : Type} [Field K] {A : Rows K I} {B : Rows K J} {C : Rows K T}

/-- Keeping all the old finite comparisons is stable under a further
insertion. A comparison may have several alternative right sides. -/
theorem compose {i : I → J} {j : J → T} (h : Preserves A.rows i B.rows)
    (k : Preserves B.rows j C.rows) : Preserves A.rows (j ∘ i) C.rows := by
  intro r ok
  let v (x : Obj K I) : Line (Obj K J) := .var (Obj.map i x)
  let t := r.image (fun s => s.image (Line.subst v))
  have eq (p : Obj K J → ℝ) (δ : ℝ) :
      Accept t p δ ↔ Accept r (p ∘ Obj.map i) δ := by
    simp [t,Accept,Fits,Line.val_subst,v,Function.comp_def]
  have pass : Valid B.rows id t := by
    intro δ hd
    filter_upwards [h _ ok] with p good
    obtain ⟨s,hs,all⟩ := good
    exact (eq p δ).mpr ⟨s,hs,fun f hf => (all f hf).trans hd.le⟩
  filter_upwards [k _ pass] with p hit
  simpa only [Function.comp_def,Obj.map_map] using (eq _ _).mp hit

theorem identity (h : Settled A.rows id) : Preserves A.rows id A.rows := by
  intro r ok
  simpa only [Obj.map_id,id_eq] using h r ok

/-- One interpolation supplies the stated upper bound for any tensor
on the enlarged list. In particular, a tensor can use old and new sites. -/
def Extension (A : Rows K I) (B : Rows K J) (i : I → J) (a b : J → I) (t : ℝ) : Prop :=
  Settled B.rows id ∧ Preserves A.rows i B.rows ∧
    (∀ y, ∀ᶠ p in B.rows, p y ≤ (1-t)*p (Obj.map (i ∘ a) y)+t*p (Obj.map (i ∘ b) y)) ∧
    B.sees (fun d => ∀ x, Between d (i (a x)) (i (b x)) x t)

theorem extend [Fintype J] (A : Rows K I) (i : I → J) (a b : J → I)
    (ha : Function.LeftInverse a i) (hb : Function.LeftInverse b i)
    (t : ℚ) (ht : t ∈ Set.Icc 0 1) :
    ∃ B : Rows K J, Extension A B i a b t := by
  obtain ⟨G,live,new,cap,close,old,up,pts⟩ :=
    geometry i a b ha hb t ht A.laws A.cap
  refine ⟨⟨G,live,new,cap⟩,close,old,fun y => ?_,pts.mono fun _ v => v.2.1⟩
  simpa only [Obj.map_map] using up y

theorem add [Fintype I] [Fintype J] (A : Rows K I) (a b : J → I)
    (t : ℚ) (ht : t ∈ Set.Icc 0 1) :
    ∃ B : Rows K (I ⊕ J),
      Extension A B Sum.inl (Sum.elim id a) (Sum.elim id b) t :=
  extend A _ _ _ (fun _ => rfl) (fun _ => rfl) t ht

theorem time_rat (r b : Cube.Batch) :
    ∃ t : ℚ, t ∈ Set.Icc 0 1 ∧ (t:ℝ) = (Cube.Frame.time r b : ℝ) := by
  let t := (r.n:ℚ)⁻¹/Cube.N r b
  have eq : (t:ℝ) = (Cube.Frame.time r b : ℝ) := by
    simp only [t,Cube.Frame.time,Cube.Batch.h,Rat.cast_div,Rat.cast_inv,Rat.cast_natCast]
  refine ⟨t,?_,eq⟩
  have unit := (Cube.Frame.time r b).2
  rw [← eq] at unit
  constructor
  · exact_mod_cast unit.1
  · exact_mod_cast unit.2

end FiniteStock
