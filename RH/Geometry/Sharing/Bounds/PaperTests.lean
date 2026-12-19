module
public import RH.Geometry.Sharing.Lanes.PaperDemand

/-! A condition on finitely many real readings is imposed uniformly on all
nonzero targets containing specified factors. At a single optimizer the
site list may depend on the optimizer. No coherent infinite price is used. -/
@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Arith Schanuel TensorPrice TensorHeight Cube
open Certified Certified.Watch OneTarget Filter Topology Certified.Kit.LocalSheet
open scoped Classical
namespace Certified.Watch
open Kit
variable {K : Type} [Field K] (Z : Kit K)

lemma paper_prod {J : Type*} (s : Finset J) (y : J → Obj K Plane)
    (nz : ∀ i ∈ s, y i ≠ 0) :
    ∀ᶠ p in paper Z, p (∏ i ∈ s, y i) = ∑ i ∈ s, p (y i) := by
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty,Finset.sum_empty] using paper_one Z
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at nz
    filter_upwards [paper_mul Z nz.1 (Finset.prod_ne_zero_iff.mpr nz.2),ih nz.2] with p h k
    rw [Finset.prod_insert hi,h,k,Finset.sum_insert hi]

lemma paper_colocate {A : Type} (x : Obj K A) (a : Plane) :
    ∀ᶠ p in paper Z, p (Obj.map (fun _ => a) x) = 0 := by
  apply paper_raw Z ∅
  intro T d _ r
  simp only [Function.comp_apply,Obj.map_map]
  exact r.colocate x _

lemma paper_star {I : Type} [Fintype I] (g : I → Plane) (a : Plane) :
    ∀ᶠ p in paper Z, p (Raw.label K g (Fin 2)).obj ≤ ∑ i, dist (g i) a := by
  let r := Raw.label K g (Fin 2)
  let c (i : I) (x : I → Fin 2) := x i
  have h (i : I) : r.lay.At (g i) (c i) := fun _ _ e => e i rfl
  let base := Obj.map (fun _ => a) r.obj
  let E (i : I) := (Raw.edge K (g i) a (Fin 2)).obj
  have k : (base * ∏ i, E i).Res r.obj := relay r.val (r.lay.map (fun _ => a)) r.lay c g
    (fun _ => a) (fun i => (h i).map _) h (fun _ _ e => funext e)
  have nz : base ≠ 0 := (Obj.map_eq_zero _ _).not.mpr (Raw.label_ne K g (Fin 2))
  have live (i) (_ : i ∈ (Finset.univ : Finset I)) : E i ≠ 0 := Raw.edge_ne K (g i) a (Fin 2)
  filter_upwards [paper_res Z k,paper_mul Z nz (Finset.prod_ne_zero_iff.mpr live),
    paper_prod Z _ _ live,paper_colocate Z r.obj a,
    eventually_all.mpr (fun i => paper_two Z (g i) a)] with p le mul pr co ed
  refine le.trans ?_
  rw [mul,pr,show p base = 0 from co,zero_add]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => ed i)

/-- A common binary label reaches every site. Its powers cover any
tensor whose finite encoding has at most that many binary digits. -/
lemma paper_star_cost {A : Type} [Fintype A] (x : Obj K A) (g : A → Plane) (w : Plane) :
    ∀ᶠ p in paper Z, p (Obj.map g x) ≤ (∑ i, dist (g i) w) * coinBits x := by
  have rel := (coin_fits x).map g
  rw [map_pow,coin,←Raw.map_obj,Raw.map_label,Function.comp_id] at rel
  filter_upwards [paper_res Z rel,Width.powered Z (Raw.label_ne K g (Fin 2)) (coinBits x),
      paper_star Z g w] with p le pow cap
  rw [pow,mul_comm] at le
  exact le.trans (mul_le_mul_of_nonneg_right cap (Nat.cast_nonneg _))

lemma paper_half (x : Obj K Plane) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ p in paper Z, p x / 2 ≤ p (halfOf x) + δ := by
  by_cases n : x = 0
  · filter_upwards [paper_zero Z] with p zero
    simp only [n,halfOf,map_zero,zero,zero_div,zero_add]
    exact hd.le
  refine ⟨{x},δ,hd,fun T nz dvd => Forces.factor nz x ?_ hd⟩
  simpa only [Check.liveFactor,ite_eq_right n] using dvd x (Finset.mem_singleton_self _)

end Certified.Watch
