module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Derivation.Control
public import RH.Tensor.Edges.Defs
public import RH.Tensor.Cost.Price

/-! A directed family of finite tables. Only the two-letter edge readings
have a prescribed limit. Prices of other objects can oscillate forever. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open Filter Topology GridApprox Book Schedule Tensor.Tropical.Units
open scoped Classical Pointwise
namespace Certified.Kit
variable {K I : Type} [Field K] [Fintype I] {B : Kit K} {d : Distance I}
  {Ω : Type*} {F : Filter Ω}

structure MovingEdges (B : Kit K) {I : Type} [Fintype I] (d : Distance I)
    {Ω : Type*} (F : Filter Ω) where
  price : Ω → Obj K I → ℝ
  law : Local B F price
  edges : ∀ i j, Tendsto (fun w => price w (Raw.edge K i j (Fin 2)).obj) F (𝓝 (d i j))

namespace MovingEdges
variable (r : MovingEdges B d F)

lemma mul {x y : Obj K I} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∀ᶠ w in F, r.price w (x*y) = r.price w x + r.price w y :=
  r.law.mul hx hy

lemma res {x y : Obj K I} (h : x.Res y) :
    ∀ᶠ w in F, r.price w y ≤ r.price w x := by
  by_cases z : y = 0
  · filter_upwards [r.law.zero,r.law.pos x] with w e p
    rwa [z,e]
  have law := (B.rules I).res z h
  filter_upwards [r.law.trade z _
    (fun _ k => (Finset.mem_singleton.mp k).symm ▸ Menu.atom (h.ne z)) law] with w hit
  obtain ⟨_,mem,j,hj,le⟩ := hit
  rw [Finset.mem_singleton.mp mem,Menu.mem_single] at hj
  exact hj ▸ le

lemma unit : ∀ᶠ w in F, r.price w 1 = 0 := by
  filter_upwards [r.mul one_ne_zero one_ne_zero] with w h
  rw [one_mul] at h
  linarith only [h]

lemma power {x : Obj K I} (nz : x ≠ 0) (n : ℕ) :
    ∀ᶠ w in F, r.price w (x^n) = (n:ℝ)*r.price w x := by
  induction n with
  | zero => simpa using r.unit
  | succ n ih =>
    filter_upwards [r.mul (pow_ne_zero n nz) nz,ih] with w h k
    rw [pow_succ,h,k,Nat.cast_succ,add_mul,one_mul]

lemma wire (i j : I) (U : Type) [Finite U] [Nonempty U] :
    Tendsto (fun w => r.price w (Raw.edge K i j U).obj) F (𝓝 (d i j * bits U)) := by
  let g : Bool → I := fun b => if b then j else i
  let y := (Raw.label K g U).obj
  let z := (Raw.label K g (Fin 2)).obj
  have y0 : y ≠ 0 := Raw.label_ne _ _ _
  have z0 : z ≠ 0 := Raw.label_ne _ _ _
  have hl : Tendsto (fun w => r.price w z) F (𝓝 (d i j)) := by
    simpa only [Raw.edge_label,z,g] using r.edges i j
  rw [Raw.edge_label]
  change Tendsto (fun w => r.price w y) F _
  refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
  obtain ⟨n,h⟩ := exists_nat_gt ((|d i j|+1)/(δ/2))
  have gpos := (div_lt_iff₀ (half_pos hδ)).mp h
  have np : (0:ℝ) < n := lt_trans (by positivity) h
  let m := ⌊n * bits U⌋₊
  have lo : (m:ℝ) ≤ n*bits U := Nat.floor_le (by exact mul_nonneg np.le (bits_nonneg _))
  have hi : n*bits U ≤ m+1 := (Nat.lt_floor_add_one _).le
  have h1 : (y^n).Res (z^m) := by
    unfold y z
    rw [Raw.label_pow,Raw.label_pow]
    apply Raw.label_le_bits
    simpa [bits_fun,bits_two]
  have h2 : (z^(m+1)).Res (y^n) := by
    unfold y z
    rw [Raw.label_pow,Raw.label_pow]
    apply Raw.label_le_bits
    simpa [bits_fun,bits_two]
  filter_upwards [r.law.pos z,r.res h1,r.res h2,r.power z0 m,r.power y0 n,r.power z0 (m+1),
    hl.eventually (gt_mem_nhds ((le_abs_self _).trans_lt (lt_add_one _))),
    Metric.tendsto_nhds.mp (hl.mul_const (bits U)) _ (half_pos hδ)] with w hz a b c e f cap close
  rw [c,e] at a
  rw [e,f,Nat.cast_succ] at b
  have near : dist (r.price w y) (r.price w z * bits U) ≤ δ/2 := by
    rw [Real.dist_eq,←mul_le_mul_iff_right₀ np, ←abs_of_pos np,←abs_mul,abs_of_pos np,abs_le]
    constructor <;> linarith only [cap,gpos,a,b,mul_le_mul_of_nonneg_right lo hz,
      mul_le_mul_of_nonneg_right hi hz]
  exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add_of_le_of_lt near close).trans_eq
    (add_halves _))

lemma finite_product {J : Type} (s : Finset J) (x : J → Obj K I) (nz : ∀ i, x i ≠ 0) :
    ∀ᶠ w in F, r.price w (∏ i ∈ s, x i) = ∑ i ∈ s, r.price w (x i) := by
  induction s using Finset.induction_on with
  | empty => simpa using r.unit
  | insert i s hi ih =>
    filter_upwards [ih,r.mul (nz i) (Finset.prod_ne_zero_iff.mpr (fun j (_ : j ∈ s) => nz j))]
      with w h k
    rw [Finset.prod_insert hi,Finset.sum_insert hi,k,h]

/-- Charge the original edges once per bit. The cap is unchanged if we
add sites to the table or place the original sites in a different order. -/
lemma cap_on {J : Type} [Fintype J] (o : J) (f : J → I) (x : Obj K J) (C : J → ℝ)
    (edge : ∀ i, ∀ᶠ w in F, r.price w (Raw.edge K (f i) (f o) (Fin 2)).obj ≤ C i) :
    ∀ᶠ w in F, r.price w (Obj.map f x) ≤ (coinBits x:ℝ) * ∑ i, C i := by
  let a := Raw.label K (id : J → J) (Fin 2)
  let c (i : J) (z : J → Fin 2) := z i
  have h (i : J) : a.lay.At i (c i) := fun _ _ e => e i rfl
  have pure : (a.lay.map (fun _ => o)).At o a.val :=
    fun _ _ e => congrArg a.val (a.lay.separate (fun i => e i rfl))
  have pure_r := (Obj.Res.pure (r:=a.map (fun _ => o)) (one_ne_zero (α:=Obj K J)) pure.pure).map f
  rw [map_one] at pure_r
  have wire := (relay a.val (a.lay.map (fun _ => o)) a.lay c id (fun _ => o)
    (fun i => (h i).map _) h (fun _ _ e => funext e)).map f
  rw [map_mul,map_prod] at wire
  have byBits := (coin_fits x).map f
  rw [map_pow] at byBits
  have live : Obj.map f (coin K J) ≠ 0 := (Obj.map_eq_zero f _).not.mpr coin_ne
  have nz := mul_ne_zero_iff.mp (wire.ne live)
  let E (i : J) := Obj.map f (Raw.edge K i o (Fin 2)).obj
  have each (i : J) : E i ≠ 0 := (Obj.map_eq_zero f _).not.mpr (Raw.edge_ne _ _ _ _)
  have cost (i : J) : ∀ᶠ w in F, r.price w (E i) ≤ C i := by
    unfold E
    rw [← Raw.map_obj,Raw.map_edge]
    exact edge i
  filter_upwards [r.res byBits,r.power live (coinBits x),r.res wire,r.mul nz.1 nz.2,
    r.res pure_r,r.unit,r.finite_product Finset.univ E each,eventually_all.mpr cost]
    with w g bits m mul pure unit paid e
  refine g.trans (bits.trans_le (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
  rw [mul] at m
  rw [unit] at pure
  exact m.trans ((add_le_add pure (paid.trans_le
    (Finset.sum_le_sum fun i _ => e i))).trans_eq (zero_add _))

lemma bounded [Nonempty I] (x : Obj K I) : ∃ M, ∀ᶠ w in F, r.price w x ≤ M := by
  obtain ⟨o⟩ := ‹Nonempty I›
  have upper := r.cap_on o id x (fun i => d i o+1) fun i =>
    ((r.edges i o).eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => h.le
  rw [Obj.map_id] at upper
  exact ⟨_,upper⟩

end MovingEdges
end Certified.Kit
end
