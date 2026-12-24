module  -- Modified for the ordinary RH proof. See NOTICE and inventory/sources.tsv.
public import RH.Prices.Requests.CommonStep
public import RH.Prices.Requests.WireMoney

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice WireGeometry
open Filter Topology GridApprox Book Schedule Tensor.Tropical.Units
open OneTarget FinitePrice
open Certified.Watch
open scoped Classical Pointwise
namespace Certified.Kit.LocalSheet
variable {K I : Type} [Field K] [Fintype I] {B : Kit K} {X : I → Plane}
  {T : Obj K I} {b : ℝ}

open OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Joint
open Real Function
open Layout (atom)
namespace Replies
open MovingEdges (money)
variable (r : Replies B X)
variable {A Y R : Type} [Finite Y] [Finite R]

def fee (X : I → Plane) (a b : I) := dist (X a) (X b)/log 2
omit [Fintype I] in
lemma self (a : I) : fee X a a = 0 := by simp [fee]
omit [Fintype I] in
lemma comm (a b : I) : fee X a b = fee X b a := by rw [fee,fee,dist_comm]

lemma comap [Finite A] (L : Layout I A) (e : Y ≃ A) (T : Y → K) (w) :
    r.money (L.comap e) T w = r.money L (T ∘ e.symm) w := by
  apply congrArg (r.price w)
  apply Raw.obj_eq.mpr
  exact .inl ⟨e,fun _ _ _ a => a, fun x => by change T x = T (e.symm (e x));simp⟩

/-- The common bound C for the label and accuracy one for the wires are
fixed before the powers are chosen. Both hold on the same family of rows. -/
private def quoted [Nonempty I] (C : ℝ) (hC : 0 ≤ C)
    (cap : ∀ᶠ w in atTop, r.price w (Raw.label K (id : I → I) Bool).obj ≤ C) :
    Quotation atTop (.trivial : AbsoluteValue K ℝ) (fee X) (Ω := Requests B I) where
  money := r.money
  σ := 1
  loss := C
  slack_nn := zero_le_one
  loss_nn := hC
  self := self
  comm := comm
  comap := r.comap
  product := by
    intro Y R _ _ L M T U nt nu
    exact r.mul (x := (Raw.of L T).obj) (y := (Raw.of M U).obj)
      (Raw.obj_ne.mpr nt) (Raw.obj_ne.mpr nu)
  wired := by
    intro a b J _ _
    change ∀ᶠ w in atTop, |r.price w (Raw.edge K a b J).obj - _| ≤ _
    simpa only [bits,Real.logb,fee,mul_div_assoc',div_mul_eq_mul_div] using
      r.wire_close a b J zero_lt_one
  power := by
    intro Y _ L T nz n
    have h := r.power (x := (Raw.of L T).obj) (Raw.obj_ne.mpr nz) n
    rw [← Raw.power_obj] at h
    exact h
  bounded := by
    intro Y _ L T _
    obtain ⟨c,h⟩ := r.bounded (Raw.of L T).obj
    refine ⟨c,?_⟩
    filter_upwards [h] with w hw
    rwa [abs_of_nonneg (r.nn w _)]
  via_table := by
    intro Y R A _ _ _ L M N T U _ _ f g hf hg _ e
    rw [funext e]
    exact r.res (x := (Raw.of L T).obj)
      (y := (Raw.of M (fun i => ∑ j, T (f (i,j)) * g (i,j))).obj)
      (Layout.res_pull_contract (N:=N) T hf hg)
  sum_hit := by
    intro Y _ L t nz
    filter_upwards [r.sum_hit L t nz,cap] with w hit le
    obtain ⟨j,ne,h⟩ := hit
    exact ⟨j,ne,h.trans (add_le_add_right le _)⟩

lemma upper [Nonempty I] {J : Type} [Fintype J] {t ε : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (p q z : J → I) (hz : ∀ i, Pose.Between (fee X) (p i) (q i) (z i) t)
    (x : Obj K J) (pos : 0 < ε) :
    ∀ᶠ w in atTop, r.price w (Obj.map z x) ≤ (1-t)*r.price w (Obj.map p x) +
       t*r.price w (Obj.map q x) + ε := by
  by_cases nz : x = 0
  · exact Eventually.of_forall fun w => by simp [nz,r.zero,pos.le]
  obtain ⟨V,rfl⟩ := x.exists_rep
  obtain ⟨C,cap⟩ := r.bounded (Raw.label K (id : I → I) Bool).obj
  have nn : 0 ≤ C := by obtain ⟨w,e⟩ := cap.exists; exact (r.nn w _).trans e
  simp only [←Raw.map_obj]
  exact (r.quoted C nn cap).upper ht p q z hz Finset.univ (by simp)
    V.lay V.val (Raw.obj_ne.mp nz) pos

end Replies
end Certified.Kit.LocalSheet
end
