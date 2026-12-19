import RH.Geometry.Reflection.Comparisons.FitCoupons
import RH.Geometry.Reflection.Lanes.GateSum
universe u
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis Reflection.Mirror PriceDescent.Window
open scoped Classical
open Filter Topology
noncomputable section
namespace ShortMirror
open FiniteMirror
open FiniteMirror.Direct (project broadcast)
variable {K S : Type} [Field K]

variable {Ω : Type*} {G : Filter Ω} (J : Ice G K)
lemma price_one : ∀ᶠ a in G, J.score a 1 = 0 := by
  filter_upwards [J.score_pow (one_ne_zero : (1:Obj K Plane) ≠ 0) 0] with a h
  simpa using h

lemma price_prod {I : Type} (F : Finset I) (v : I → Obj K Plane) (nv : ∀ i, v i ≠ 0) :
    ∀ᶠ a in G, J.score a (∏ i ∈ F, v i) = ∑ i ∈ F, J.score a (v i) := by
  induction F using Finset.induction with
  | empty => simpa using price_one J
  | @insert i F hi h =>
    filter_upwards [h,J.score_mul (nv i)
      (show (∏ j ∈ F, v j) ≠ 0 from Finset.prod_ne_zero_iff.mpr (fun j _ => nv j))] with a e z
    rw [Finset.prod_insert hi,Finset.sum_insert hi,z,e]

theorem feed : Feed.{u} K S := by
  intro i j T nt z eq g f d s h
  let wire (a : Option Plane) := a.elim (1 : Obj K Plane) (fun y => (Raw.edge K y z (Fin 2)).obj)
  have nz (a) : wire a ≠ 0 := by
    cases a
    · exact one_ne_zero
    · exact Raw.edge_ne _ _ _ _
  let block (u : S → Option Plane) := ∏ x : s, wire (u x)
  let cost (u : S → Option Plane) := ∑ x : s, (u x).elim 0 (fun y => dist y z + 1)
  have na (u) : block u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => nz _
  refine ⟨block g,block f,∑ x : s, d x,cost g + cost f,na g,na f,?_,?_⟩
  · intro Ω G J
    have pay (u : S → Option Plane) : ∀ᶠ a in G, J.score a (block u) ≤ cost u := by
      have test (x : s) : ∀ᶠ a in G, J.score a (wire (u x)) ≤
          (u x).elim 0 (fun y => dist y z + 1) := by
        cases u x with
        | none => exact (price_one J).mono fun _ e => e.le
        | some y => exact (J.score_edge y z).mono fun _ e => e.le.trans (le_add_of_nonneg_right zero_le_one)
      filter_upwards [eventually_all.mpr test,
        price_prod J Finset.univ (fun x : s => wire (u x)) (fun _ => nz _)] with a ok v
      exact v.trans_le (Finset.sum_le_sum (fun j _ => ok j))
    filter_upwards [pay g,pay f] with q x y
    exact add_le_add x y
  apply Obj.Res.trans _ (broadcast (i z) _)
  simp only [block,map_prod,← Finset.prod_mul_distrib,← Finset.prod_pow_eq_pow_sum]
  refine Obj.Res.prod fun x _ => ?_
  have skip (u : Plane → S) (v) : (Obj.map u (wire v)).Res 1 := Obj.Res.one (by simpa using nz v)
  have free := Obj.Res.one (pow_ne_zero (d x) nt)
  rcases h x x.property with ⟨y,l,e⟩ | ⟨y,r,e⟩ | t
  · have w : Obj.map i (wire (g x)) = (Raw.edge K x.val (i z) (Fin 2)).obj := by
      rw [l]
      change Obj.map i (Raw.edge K y z (Fin 2)).obj = _
      rw [← Raw.map_obj,Raw.map_edge,e]
    simpa only [mul_one,w] using ((Obj.Res.refl (Obj.map i (wire (g x)))).mul (skip j (f x))).mul free
  · have w : Obj.map j (wire (f x)) = (Raw.edge K x.val (i z) (Fin 2)).obj := by
      rw [r]
      change Obj.map j (Raw.edge K y z (Fin 2)).obj = _
      rw [← Raw.map_obj,Raw.map_edge,e,eq]
    simpa only [one_mul,mul_one,w] using ((skip i (g x)).mul (Obj.Res.refl (Obj.map j (wire (f x))))).mul free
  · simpa only [one_mul] using ((skip i (g x)).mul (skip j (f x))).mul t

end ShortMirror
