module
public import RH.Prices.WireGrid.Average.CubeLayer
public import RH.Prices.Layer.StockMotionRows

@[expose] public section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed InsertRows
open scoped Classical
noncomputable section
namespace FiniteStock.CubeMean
variable {K I J Y : Type} [Field K]

variable {G : Type} [Group G] [Fintype G]

def forget : Sites I Y G → I ⊕ Y := Sum.map id Prod.fst

def pick : I ⊕ Y → Sites I Y G := Sum.map id (fun y => (y,1))

/-- When the original columns are a group, only left multiplication
is required for the alignment of the sample. -/
structure Shifts (B : Rows K (I ⊕ Y)) (u : Y → G → I) : Prop where
  cost {J : Type} (V : Obj K J) (y : J → Y) (π : J → G) :
    ∀ᶠ p in B.rows, (Fintype.card G : ℝ) * p (Obj.map (Sum.inr ∘ y) V) ≤
      ∑ g : G, p (Obj.map (fun j => Sum.inl (u (y j) (π j * g))) V)
  dist (y : Y) (z : I) :
    B.sees fun d => (Fintype.card G : ℝ) * d (Sum.inr y) (Sum.inl z) ≤
      ∑ g : G, d (Sum.inl (u y g)) (Sum.inl z)

variable [Fintype I] [Fintype Y]

/-- On the settled table a leg can be moved to another representative
of the same row without increasing its price. -/
lemma reroute (B : Rows K (Sites I Y G))
    (zero : ∀ y g h, B.sees fun d => d (row y g) (row y h) ≤ 0)
    (V : Obj K (Sites I Y G)) (s : G) :
    ∀ᶠ p in B.rows, p (Obj.map (pick ∘ forget) V) ≤ p (Obj.map (shift s) V) := by
  obtain ⟨r,rfl⟩ := V.exists_rep
  obtain ⟨n,hn⟩ := exists_nat_gt (bits r.X)
  have each (j : Sites I Y G) :
      B.sees fun d => d ((pick ∘ forget) j) (shift s j) ≤ 0 := by
    rcases j with i | ⟨y,g⟩
    · exact B.meaning.mono fun _ m => (m.self (.inl i)).le
    exact zero y 1 (g*s)
  filter_upwards [motion B (pick ∘ forget) (shift s) r n hn.le,eventually_all.mpr each] with p h d
  exact h.trans (add_le_of_nonpos_right
    (mul_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos fun j _ => d j) (Nat.cast_nonneg _)))

/-- A zero diameter in each row allows choosing its first representative
for every leg of a tensor. -/
theorem finish {A : Rows K I} {u : Y → G → I} {C : Rows K (Sites I Y G)}
    (cl : Settled C.rows id) (old : Preserves A.rows Sum.inl C.rows) (avg : Average C u)
    (zero : ∀ y g h, C.sees fun d => d (row y g) (row y h) ≤ 0) :
    ∃ B : Rows K (I ⊕ Y), Settled B.rows id ∧ Preserves A.rows Sum.inl B.rows ∧ Shifts B u := by
  let B : Rows K (I ⊕ Y) := lift C pick
  have h (V : Obj K (Sites I Y G)) :
      ∀ᶠ p in B.rows, (Fintype.card G : ℝ)*p (Obj.map forget V) ≤
        ∑ g : G, p (Obj.map (Sum.inl ∘ origin u ∘ shift g) V) := by
    apply eventually_map.mpr
    filter_upwards [avg V,eventually_all.mpr (reroute C zero V)] with p a e
    have v := (Finset.sum_le_sum (s:=Finset.univ) (fun g _ => e g)).trans a
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at v
    simp only [Obj.map_map]
    exact v
  refine ⟨B,?_,through old rfl,⟨?_,?_⟩⟩
  · intro r v
    have t := cl.linear (fun y => Line.var (Obj.map (pick (G:=G) (I:=I) (Y:=Y)) y))
    exact eventually_map.mpr (t _ fun δ hd => eventually_map.mp (v δ hd))
  · intro J V y π
    let a : J → Sites I Y G := fun j => row (y j) (π j)
    have t := h (Obj.map a V)
    simp only [Obj.map_map] at t
    exact t
  · intro y z
    have w := h (Raw.edge K (row y 1) (.inl z) (Fin 2)).obj
    filter_upwards [w] with p v
    simp only [←Raw.map_obj,Raw.map_edge] at v
    simpa only [one_mul,Function.comp_apply,origin,shift,row,forget,Sum.map_inl,Sum.map_inr,Sum.elim_inl,Sum.elim_inr,distTable,id_eq] using v

end FiniteStock.CubeMean
