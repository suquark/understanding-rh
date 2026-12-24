module
public import RH.Prices.Fractions.ScaleIntrinsic

/-! A common bit on any prescribed finite list can be supplied by a
star. Its price is bounded independently of the dilation. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open OAI.NumberTheory.ExtendedRiemannHypothesis Patch ShortFit Filter Unfixed
open CatLocal.Approx
open scoped Classical
namespace InsertRows
variable {K I : Type} [Field K] {A : Rows K I} {o x z p q : I}

namespace Uniform.Regular
variable {G : Filter (Row K)} (h : Regular G)
include h

theorem star [Fintype I] (f : I → Plane) (a : I) :
    ∀ᶠ w in G, w (Obj.map f (coin K I)) ≤ ∑ i, size (f i-f a) := by
  have bound : ∀ᶠ w in G, w (Obj.map f (coin K I)) ≤ ∑ i, distTable w (f i) (f a) := by
    apply h.batch
    intro B
    have aux := (B.read f 1 zero_le_one).star a
    unfold Rows.read at aux
    rw [eventually_map] at aux
    simpa only [distTable,one_mul,mapped (i:=f)] using aux
  filter_upwards [bound,eventually_all.mpr fun i => h.shift (f i) (f a),
    eventually_all.mpr fun i => h.length_upper (f i-f a)] with w b c e
  exact b.trans (Finset.sum_le_sum fun i _ => (c i).trans_le (e i))

theorem bounded : Bounded G := by
  intro T
  let S := insert (0 : Plane) T.finite_supp.toFinset
  let a : ↥S := ⟨0,Finset.mem_insert_self ..⟩
  let f : ↥S → Plane := Subtype.val
  let j : Plane → ↥S := fun x => if h : x ∈ S then ⟨x,h⟩ else a
  have back : Obj.map f (Obj.map j T) = T := by
    rw [Obj.map_map]
    refine Eq.trans ?_ (Obj.map_id T)
    apply Obj.map_congr
    intro x hx
    have mem : x ∈ S := Finset.mem_insert_of_mem (T.finite_supp.mem_toFinset.mpr hx)
    simp [j,f,mem]
  have pay := (h.laws.pull f).covers (h.star f a) (Obj.map j T)
  exact ⟨(coinBits (Obj.map j T):ℝ) * ∑ i, size (f i-f a),by
    filter_upwards [pay] with w e
    simpa only [id_eq,back] using e.2⟩

end Uniform.Regular
end InsertRows
end
